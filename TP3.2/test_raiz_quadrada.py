import math
from itertools import product

import pytest
from z3 import BitVecVal, Solver, is_true, sat, simplify, substitute, unsat

import raiz_quadrada
from raiz_quadrada import CFA

WS = (2, 4, 6, 8)

@pytest.fixture(scope="session")
def nb():
    # corre o notebook uma vez e devolve as definicoes das celulas (spacer, bmc_err, etc)
    _, defs = raiz_quadrada.app.run()
    return defs

# r1
@pytest.mark.parametrize("tipo", ("Int", "BitVec"))
def test_ordem_atribuicoes(tipo):
    # s = s + t usa o t ja atualizado: (n, r, s, t) = (20, 1, 4, 3) -> (20, 2, 9, 5)
    cfa = CFA(8, 100, tipo)
    n, r, s, t = cfa.X
    n_, r_, s_, t_ = cfa.X_
    sol = Solver()
    sol.add(cfa.T("body"), *[x == cfa._c(v) for x, v in zip(cfa.X, (20, 1, 4, 3))])
    assert sol.check() == sat
    m = sol.model()
    assert [m.eval(x).as_long() for x in cfa.X_] == [20, 2, 9, 5]

@pytest.mark.parametrize("tipo", ("Int", "BitVec"))
def test_wp_coincide_com_T(tipo):
    # T e deterministica: wp_l(Q)(X) <-> Q(X') sempre que T_l(X, X')
    cfa = CFA(4, 16, tipo)
    for l in CFA.LOCS:
        sol = Solver()
        sol.add(cfa.T(l), cfa.wp(l, cfa.post(cfa.X)) != cfa.post(cfa.X_))
        assert sol.check() == unsat, l

@pytest.mark.parametrize("tipo", ("Int", "BitVec"))
def test_overflow_igual_a_soma_exata(tipo):
    # overflow(s, t) <-> s + (t + 2) > 2^w - 1, calculado em inteiros de python
    w = 4
    cfa = CFA(w, 1 << w, tipo)
    _, _, s, t = cfa.X
    for sv, tv in product(range(1 << w), repeat=2):
        e = substitute(cfa.overflow(), (s, cfa._c(sv)), (t, cfa._c(tv)))
        assert is_true(simplify(e)) == (sv + tv + 2 > cfa.L), (sv, tv)

def test_post_bitvec_sem_wrap():
    # r^2 e (r+1)^2 nao podem dar a volta, mesmo com r = 2^w - 1
    w = 4
    cfa = CFA(w, 1 << w, "BitVec")
    n, r, _, _ = cfa.X
    for nv, rv in product(range(1 << w), repeat=2):
        e = substitute(cfa.post(), (n, BitVecVal(nv, w)), (r, BitVecVal(rv, w)))
        assert is_true(simplify(e)) == (rv * rv <= nv < (rv + 1) ** 2), (nv, rv)

@pytest.mark.parametrize("modo", ("pre", "pos"))
def test_estrutura_chcs(nb, modo):
    cfa = CFA(4, nb["B_max"](4), "Int")
    fn = nb["chcs_pre"] if modo == "pre" else nb["chcs_pos"]
    sis, sis_np = fn(cfa), fn(cfa, post=False)
    assert set(sis["F"]) == set(CFA.LOCS)
    assert [k for k, _ in sis["clauses"]] == [
        "init->system", "system->do", "do->stop", "do->body", "do->error",
        "body->do", "stop->post", "error->false",
    ]
    assert "stop->post" not in [k for k, _ in sis_np["clauses"]]

@pytest.mark.parametrize("tipo", ("BitVec", "Int"))
@pytest.mark.parametrize("w", (2, 4))
@pytest.mark.parametrize("modo", ("pre", "pos"))
def test_spacer_seguro(nb, tipo, w, modo):
    # nunca unsat com B_max e, se sat, o modelo valida todas as clausulas
    fn = nb["chcs_pre"] if modo == "pre" else nb["chcs_pos"]
    sis = fn(CFA(w, nb["B_max"](w), tipo))
    st, res = nb["spacer"](sis, 3000)
    assert st in ("sat", "unknown")
    if st == "sat":
        assert nb["check_model"](sis, res)

@pytest.mark.parametrize("w", (2, 4))
def test_spacer_inseguro_bitvec(nb, w):
    cfa = CFA(w, nb["B_max"](w) + 1, "BitVec")
    st, tr = nb["spacer"](nb["chcs_pre"](cfa), 5000)
    assert st != "sat"
    if st == "unsat":
        assert nb["check_trace"](cfa, tr)

# r3
@pytest.mark.parametrize("w", range(2, 13, 2))
def test_sim_isqrt_e_B_max(nb, w):
    sim, B_max = nb["sim_prog"], nb["B_max"]
    primeiro = None
    for n in range(1 << w):
        r = sim(n, w)
        if r is None:
            primeiro = n if primeiro is None else primeiro
        else:
            assert r == math.isqrt(n), n
    assert primeiro == B_max(w)

@pytest.mark.parametrize("w", WS)
def test_B_max_seguro_bmc(nb, w):
    # nenhum traco ate error com B_max
    assert nb["bmc_err"](CFA(w, nb["B_max"](w), "Int")) is None

@pytest.mark.parametrize("w", WS)
def test_B_max_mais_1_inseguro(nb, w):
    b = nb["B_max"](w)
    cfa = CFA(w, b + 1, "Int")
    tr = nb["bmc_err"](cfa)
    assert tr is not None and nb["check_trace"](cfa, tr)
    assert tr[-1][0] == "error"
    assert tr[1][1][0] == b  # unico n novo permitido por B + 1
    assert len(tr) - 1 == 2 ** (w // 2 + 1) - 2  # passos ate error

def test_check_trace_rejeita_traco_adulterado(nb):
    cfa = CFA(4, nb["B_max"](4) + 1, "Int")
    tr = nb["bmc_err"](cfa)
    l, (n, r, s, t) = tr[2]
    assert not nb["check_trace"](cfa, tr[:2] + [(l, (n, r + 1, s, t))] + tr[3:])
    assert not nb["check_trace"](cfa, tr[:-1])  # nao termina em error

@pytest.mark.parametrize("w", (2, 4, 6, 8, 16, 32, 64))
def test_invariante_seguro(nb, w):
    cfa = CFA(w, nb["B_max"](w), "Int")
    ok, _ = nb["check_interp"](cfa, "pre", nb["cand_pre"](cfa))
    assert ok

@pytest.mark.parametrize("w", (2, 4, 8, 32))
def test_invariante_falha_com_B_mais_1(nb, w):
    # so a clausula do ramo do -> error deixa de ser valida
    cfa = CFA(w, nb["B_max"](w) + 1, "Int")
    ok, res = nb["check_interp"](cfa, "pre", nb["cand_pre"](cfa))
    assert not ok
    assert {k for k, v in res.items() if v != "unsat"} == {"do->error"}

# r4
@pytest.mark.parametrize("w", (2, 4, 6))
def test_rho_execucao_concreta(nb, w):
    rho = nb["rho"]
    for n in range(nb["B_max"](w)):
        r, s, t = 0, 1, 1
        while s <= n:
            antes = rho((n, r, s, t))
            assert antes >= 0
            r, t = r + 1, t + 2
            s = s + t
            assert rho((n, r, s, t)) < antes


@pytest.mark.parametrize("w", (2, 4, 8, 32, 64))
def test_terminacao_invariante_r3(nb, w):
    assert nb["check_term_r3"](CFA(w, nb["B_max"](w), "Int"))

@pytest.mark.parametrize("w", (2, 4, 8))
def test_terminacao_chcs(nb, w):
    sis = nb["chcs_term"](CFA(w, nb["B_max"](w), "Int"))
    st, res = nb["spacer"](sis, 5000)
    assert st in ("sat", "unknown")
    if st == "sat":
        assert nb["check_term_model"](sis, res)
