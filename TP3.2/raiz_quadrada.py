# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import time
    from z3 import (
        And,
        Or,
        Not,
        Implies,
        ForAll,
        BoolVal,
        BoolSort,
        Int,
        IntVal,
        IntSort,
        BitVec,
        BitVecVal,
        BitVecSort,
        ZeroExt,
        ULT,
        ULE,
        UGT,
        BVAddNoOverflow,
        Function,
        Solver,
        SolverFor,
        substitute,
        sat,
        unsat,
        Then,
    )
    import math


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # Raiz quadrada
    Consideramos o seguinte programa imperativo:
    ```
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```
    onde $n, r, s, t$ são variáveis de $w$ bits sem sinal (com $w = 2k, k \in \mathbb{Z}^+$), i.e. tomam valores em $[0, 2^w -1]$.

    Denotemos por $r_i, s_i, t_i$ os valores das variáveis ao fim na $i$-ésima iteração do ciclo. Podemos observar que:
    - $r_i = i$
    - $t_i = 2i + 1 = 2 r_i + 1$
    - $s_i = (i + 1)^2 = (r_i + 1)^2$

    Quando o ciclo termina ($s_i > n$) sem overflow, temos $r_i^2 \leq n < (r_i + 1)^2$ i.e.. $r_i = \lfloor \sqrt n \rfloor$
    """)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R1: Identificar o CFA

    Começamos com um vetor de estado $X = (n, r, s, t)$ parametrizado por $w$ e por um upperbound $B$ (i.e. $B \leq 2^w$). $\texttt{tipo} \in \{{\texttt{BitVec}, \texttt{Int}}\}$.

    Temos locais `system`, `do`, `body`, `stop` e `error`. Separamos o local da decisão (`do`) do corpo do ciclo (`body`), Assim a transição da decisão é a identidade.
    Baseado nas notas da 3a parte, fazemos a verificação de overflow a priori, i.e. nos ramos `do -> error` e `do -> stop`. Desta forma atingimos `error` no passo anterior da soma resultar num overflow.
    Usamos `BvAddNoOverflow` para detectar overflow sem alargar as variáveis de estado.

    Em `BitVec` testamos primeiro $t+2$ e só depois $s+(t+2)$, i.e. a segunda soma só é avaliada se a primeira não deu a volta.
    Nenhuma outra operação dá a volta antes deste teste: só se entra em body sem overflow, e aí $r+1 \leq 2^{w/2}-1$; e na pós-condição estendemos para $2w+1$ bits, onde $(r+1)^2 \leq 2^{2w}$ cabe sempre.
    Preferimos `BVAddNoOverflow` a alargar as variáveis para que o estado continue com $w$ bits, como no programa
    """)
    return


@app.cell
def _():
    # uso de LLM: diagrama foi gerado a partir de um desenho
    # https://share.gemini.google/0a4Ibz9LzAZj

    mo.mermaid(
        """
        flowchart TD
            system["<b>system</b><br/>T : n' = n, r' = 0, s' = 1, t' = 1"]
            do["<b>do</b><br/>T : x' = x"]
            stop(["<b>Stop</b><br/>T : x' = x<br/>inv' = r² ≤ n < (r+1)²"])
            error(["<b>error</b><br/>T : x' = x"])
            body["<b>body</b><br/>T : n' = n, r' = r + 1, t' = t + 2<br/>s' = s + t + 2"]

            system -->|"0 ≤ n < B"| do
            do -->|"s > n"| stop
            do -->|"s ≤ n ∧ overflow(s, t)"| error
            do -->|"s ≤ n ∧ ¬overflow(s, t)"| body
            body -->|"True"| do
        """
    )
    return


@app.class_definition
class CFA:
    LOCS = ["system", "do", "body", "stop", "error"]
    INIT_LOC = "system"
    STOP_LOC = "stop"
    ERROR_LOC = "error"

    def __init__(self, w: int, B: int, tipo: str = "BitVec"):
        # useful: https://z3prover.github.io/api/html/namespacez3py.html#a9fac3a80c523aa1b76ec03917bfdc7e5
        assert w >= 2 and w % 2 == 0
        assert 0 < B <= (1 << w)
        assert tipo in ("BitVec", "Int")

        self.w = w
        self.B = B
        self.tipo = tipo
        self.L = (1 << w) - 1

        if tipo == "BitVec":
            self.sort = BitVecSort(w)
            self.X = [BitVec(v, w) for v in ("n", "r", "s", "t")]
            self.X_ = [BitVec(v + "_", w) for v in ("n", "r", "s", "t")]
        else:
            self.sort = IntSort()
            self.X = [Int(v) for v in ("n", "r", "s", "t")]
            self.X_ = [Int(v + "_") for v in ("n", "r", "s", "t")]

        self.edges = [
            ("system", "do"),
            ("do", "stop"),
            ("do", "body"),
            ("do", "error"),
            ("body", "do"),
        ]

    def _c(self, val: int):
        # conversao para reaproveitarmos codigo
        return (
            BitVecVal(val, self.w)
            if self.tipo == "BitVec"
            else IntVal(val)
        )

    def overflow(self, X=None):
        X = self.X if X is None else X
        _, _, s, t = X
        if self.tipo == "BitVec":
            two = self._c(2)
            return Or(
                Not(BVAddNoOverflow(t, two, False)),
                Not(BVAddNoOverflow(s, t + two, False)),
            )
        return s + t + 2 > self.L

    def T(self, loc: str, X=None, X_=None):
        # relacao de transicao
        X = self.X if X is None else X
        X_ = self.X_ if X_ is None else X_
        n, r, s, t = X
        n_, r_, s_, t_ = X_

        if loc == "system":
            return And(
                n_ == n,
                r_ == self._c(0),
                s_ == self._c(1),
                t_ == self._c(1),
            )
        if loc in ("do", "stop", "error"):
            return And(n_ == n, r_ == r, s_ == s, t_ == t)
        if loc == "body":
            return And(
                n_ == n,
                r_ == r + self._c(1),
                t_ == t + self._c(2),
                s_ == s + t + self._c(2),
            )
        raise ValueError(f"local nao existe: {loc}")

    def sw(self, src: str, dst: str, X=None):
        X = self.X if X is None else X
        n, _, s, _ = X

        if (src, dst) == ("system", "do"):
            if self.tipo == "BitVec":
                return (
                    BoolVal(True)
                    if self.B == (1 << self.w)
                    else ULT(n, self._c(self.B))
                )
            return And(n >= 0, n < self.B)
        if (src, dst) == ("do", "stop"):
            return UGT(s, n) if self.tipo == "BitVec" else (s > n)
        if (src, dst) == ("do", "body"):
            cond = ULE(s, n) if self.tipo == "BitVec" else (s <= n)
            return And(cond, Not(self.overflow(X)))
        if (src, dst) == ("do", "error"):
            cond = ULE(s, n) if self.tipo == "BitVec" else (s <= n)
            return And(cond, self.overflow(X))
        if (src, dst) == ("body", "do"):
            return BoolVal(True)
        raise ValueError(f"ramo nao existe: ({src} -> {dst})")

    def post(self, X=None):
        # sem wrap-around p bitvec
        X = self.X if X is None else X
        n, r, _, _ = X
        if self.tipo == "BitVec":
            ext = self.w + 1
            n_e = ZeroExt(ext, n)
            r_e = ZeroExt(ext, r)
            r1_e = r_e + BitVecVal(1, self.w + ext)
            return And(ULE(r_e * r_e, n_e), ULT(n_e, r1_e * r1_e))
        return And(r * r <= n, n < (r + 1) * (r + 1))

    def wp(self, loc: str, Q):
        _, r, s, t = self.X
        if loc == "system":
            return substitute(
                Q, (r, self._c(0)), (s, self._c(1)), (t, self._c(1))
            )
        if loc in ("do", "stop", "error"):
            return Q
        if loc == "body":
            return substitute(
                Q,
                (r, r + self._c(1)),
                (t, t + self._c(2)),
                (s, s + t + self._c(2)),
            )
        raise ValueError(f"local nao existe: {loc}")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Para cada local mostramos que $wp_\ell(\varphi)$, com $\varphi$ a pós-condição do programa, e verificamos que $wp_\ell$ coincide com a relação de transição $T_\ell$; como $T_\ell$ é determinística, $wp_\ell(Q)(X) \leftrightarrow Q(X')$ sempre que $T_\ell(X, X')$.
    """)
    return


@app.cell
def _():
    def run_wp(w=4):
        cfas = {tipo: CFA(w, 1 << w, tipo) for tipo in ("Int", "BitVec")}
        rows = []
        for l in CFA.LOCS:
            row = {"Local": l}
            for tipo, cfa in cfas.items():
                Q = cfa.post
                s = Solver()
                s.add(cfa.T(l), Not(cfa.wp(l, Q(cfa.X)) == Q(cfa.X_)))
                row[f"wp ok ({tipo})"] = s.check() == unsat
                if tipo == "Int":
                    row["wp_l(post)"] = str(cfa.wp(l, Q(cfa.X)))
            rows.append(row)
        return rows

    mo.ui.table(run_wp())
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R2

    A partir deste CFA nós construímos dois sistemas lineares de CHCs: um voltado a pré-condições e outro voltado a pós-condições.


    - **`chcs_pre`**: para cada $P_\ell(X)$
     1. $\top \to P_{\texttt{system}}(X)$.
     2. para cada ramo $(\ell, \ell')$:
      $T_\ell(X, X') \land sw_{\ell,\ell'}(X') \land P_\ell(X) \to P_{\ell'}(X')$ (usa a transição da origem $\ell$ e avalia a guarda no pos-estado $X'$).

    - **`chcs_pos`**: para cada $Q_\ell(X)$
      1. $T_{\texttt{system}}(X, X') \to Q_{\texttt{system}}(X')$.
      2. para cada ramo $(\ell, \ell')$:
       $T_{\ell'}(X, X') \land sw_{\ell,\ell'}(X) \land Q_\ell(X) \to Q_{\ell'}(\mathsf{X}')$ (usa a transição do destino $\ell'$ e avalia a guarda no pré-estado $X$).



    Em ambos adicionamos dois objetivos nos locais terminais:
    1. **correcao parcial**: $P_{\texttt{stop}}(X) \land \neg\varphi(X) \to \bot$
    2. **segurança**: $P_{\texttt{error}}(X) \to \bot$
    (ambos analogos para $Q$)

    A função `spacer` resolve o sistema com `SolverFor("HORN")`:
    - se devolver sat, extraimos a fórmula simbólica de cada local com `model_completion=False` (para não colapsar as variáveis livres $X$ em zeros)
    - se devolver unsat, tentamos reconstruir o traço concreto até error com BMC
    - se exceder o limite de tempo devolve unknown

    Definimos o gerador de cláusulas `_bodies` para servir tanto para a pesquisa do spacer, quanto para a verificação direta de invariantes (todo: discutir em R3).
    """)
    return


@app.cell
def _():
    def _bodies(cfa, M, modo, post=True):
        X, X_ = cfa.X, cfa.X_
        if modo == "pre":
            cs = [("init->system", Implies(BoolVal(True), M[cfa.INIT_LOC](X)))]
            for o, d in cfa.edges:
                c = Implies(
                    And(cfa.T(o, X, X_), cfa.sw(o, d, X_), M[o](X)), M[d](X_)
                )
                cs.append((f"{o}->{d}", c))
        else:
            cs = [
                (
                    "init->system",
                    Implies(cfa.T(cfa.INIT_LOC, X, X_), M[cfa.INIT_LOC](X_)),
                )
            ]
            for o, d in cfa.edges:
                c = Implies(
                    And(cfa.T(d, X, X_), cfa.sw(o, d, X), M[o](X)), M[d](X_)
                )
                cs.append((f"{o}->{d}", c))
        if post:
            cs.append(
                (
                    "stop->post",
                    Implies(
                        And(Not(cfa.post(X)), M[cfa.STOP_LOC](X)),
                        BoolVal(False),
                    ),
                )
            )
        cs.append(
            ("error->false", Implies(M[cfa.ERROR_LOC](X), BoolVal(False)))
        )
        return cs

    def _mk_chcs(cfa, modo, post=True):
        pref = "P" if modo == "pre" else "Q"
        sorts = [cfa.sort] * 4 + [BoolSort()]
        F = {l: Function(f"{pref}_{l}", *sorts) for l in cfa.LOCS}
        M = {l: (lambda vs, f=f: f(*vs)) for l, f in F.items()}
        cls = [
            (k, ForAll(cfa.X + cfa.X_, c))
            for k, c in _bodies(cfa, M, modo, post)
        ]
        return {"cfa": cfa, "modo": modo, "post": post, "F": F, "clauses": cls}

    def chcs_pre(cfa, post=True):
        return _mk_chcs(cfa, "pre", post)

    def chcs_pos(cfa, post=True):
        return _mk_chcs(cfa, "pos", post)

    # procurar o traco ate error com bmc
    def bmc_err(cfa, max_k=None):
        max_k = (1 << (cfa.w // 2)) + 1 if max_k is None else max_k
        mk = lambda i: [
            BitVec(f"{v}_{i}", cfa.w)
            if cfa.tipo == "BitVec"
            else Int(f"{v}_{i}")
            for v in ("n", "r", "s", "t")
        ]
        for k in range(max_k + 1):
            locs = ["system", "do"] + ["body", "do"] * k + ["error"]
            S = [mk(i) for i in range(len(locs))]
            s = Solver()
            for i in range(len(locs) - 1):
                o, d = locs[i], locs[i + 1]
                s.add(cfa.T(o, S[i], S[i + 1]), cfa.sw(o, d, S[i + 1]))
            if s.check() == sat:
                m = s.model()
                return [
                    (
                        l,
                        tuple(
                            m.eval(v, model_completion=True).as_long()
                            for v in st
                        ),
                    )
                    for l, st in zip(locs, S)
                ]
        return None

    def spacer(sis, timeout=10000):
        s = SolverFor("HORN")
        s.set("timeout", timeout)
        for _, cl in sis["clauses"]:
            s.add(cl)
        r = s.check()
        cfa = sis["cfa"]
        if r == sat:
            m = s.model()
            interp = {
                l: (
                    m.eval(f(*cfa.X), model_completion=False)
                    if m[f] is not None
                    else BoolVal(l == cfa.INIT_LOC and sis["modo"] == "pre")
                )
                for l, f in sis["F"].items()
            }
            return "sat", interp
        if r == unsat:
            # tentamos achar o traco se w nao for mutio grande
            return "unsat", (bmc_err(cfa) if cfa.w <= 16 else None)
        return "unknown", None

    def check_interp(cfa, modo, M, post=True, timeout=10000):
        res = {}
        for k, c in _bodies(cfa, M, modo, post):
            s = Solver()
            s.set("timeout", timeout)
            s.add(Not(c))
            res[k] = str(s.check())
        return all(v == "unsat" for v in res.values()), res

    def check_model(sis, interp, timeout=10000):
        cfa = sis["cfa"]
        M = {
            l: (lambda vs, e=e: substitute(e, *zip(cfa.X, vs)))
            for l, e in interp.items()
        }
        ok, _ = check_interp(cfa, sis["modo"], M, sis["post"], timeout)
        return ok

    return bmc_err, chcs_pos, chcs_pre, check_interp, check_model, spacer


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    No nosso sistema, pudemos observar que mesmo para valores extremos ($w = 2$ e timeout de 60s ), o spacer responde unknown no caso do int, o que demonstra a limitação apontada no enunciado para condições não-lineares.
    Para o BitVec, o spacer começa a demorar a partir de valores $w > 6$.
    """)
    return


@app.cell
def _():
    # uso de LLM: para gerar os sliders dinâmicos. modificamos os valores e limites para e.g. aproximar do comportamento esperado para cada w, timeouts que não travem, etc
    # https://share.gemini.google/UEGtcDgfez3E
    w_bv = mo.ui.slider(
        2,
        12,
        step=2,
        value=8,
        show_value=True,
        debounce=True,
        label="w max (BitVec)",
    )
    w_int = mo.ui.slider(
        2,
        12,
        step=2,
        value=6,
        show_value=True,
        debounce=True,
        label="w max (Int)",
    )
    tout = mo.ui.slider(
        1,
        60,
        step=1,
        value=5,
        show_value=True,
        debounce=True,
        label="Timeout (s)",
    )
    mo.hstack([w_bv, w_int, tout], justify="start", gap=2)
    return tout, w_bv, w_int


@app.cell
def _(chcs_pos, chcs_pre, check_model, spacer, tout, w_bv, w_int):
    ws_bv = tuple(range(2, w_bv.value + 1, 2))
    ws_int = tuple(range(2, w_int.value + 1, 2))
    t_ms = tout.value * 1000

    def B_max(w):
        return ((1 << (w // 2)) - 1) ** 2

    def run_r2(ws_bv=(2, 4, 6, 8), ws_int=(2, 4, 6), timeout=5000):
        rows = []
        for tipo, ws in [("BitVec", ws_bv), ("Int", ws_int)]:
            for w in ws:
                cfa = CFA(w, B_max(w), tipo)
                for modo, fn in [("pre", chcs_pre), ("pos", chcs_pos)]:
                    sis = fn(cfa)
                    t0 = time.perf_counter()
                    st, res = spacer(sis, timeout)
                    dt = time.perf_counter() - t0
                    rows.append(
                        {
                            "Tipo": tipo,
                            "w": w,
                            "B": cfa.B,
                            "Sistema": f"chcs_{modo}",
                            "Resultado": st,
                            "Tempo (s)": round(dt, 3),
                            "Modelo valido": check_model(sis, res)
                            if st == "sat"
                            else None,
                        }
                    )
        return rows

    mo.ui.table(run_r2(ws_bv, ws_int, t_ms))
    return (B_max,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R3

    Seja $w = 2k$ ($k \ge 1$) a largura em bits das variáveis sem sinal, cujo maior valor representável é $2^w - 1 = 2^{2k} - 1$

    .No início de cada iteração $i \ge 0$ do ciclo (antes de qualquer overflow), os valores das variáveis satisfazem:

    $$
    r = i, \qquad t = 2i + 1, \qquad s = (i + 1)^2
    $$

    Quando o ciclo entra no corpo, a soma executada após atualizar $t' = t + 2 = 2i + 3$ é:

    $$
    s' = s + t' = (i + 1)^2 + (2i + 3) = (i + 2)^2
    $$

    Ocorre overflow quando $s' > 2^w - 1$, i.e.:

    $$
    (i + 2)^2 \ge 2^{2k} \Rightarrow i + 2 \ge 2^k \Rightarrow i \ge 2^k - 2
    $$

    Na primeira iteração em que o overflow pode acontecer, temos $i = 2^k - 2$, momento em que $s = (i + 1)^2 = (2^k - 1)^2$.
    Para que o programa não entre nessa iteração (e termine antes de provocar overflow), a guarda do ciclo $s \le n$ tem:

    $$
    n < (2^k - 1)^2 = \left(2^{w/2} - 1\right)^2
    $$

    Como a pré-condição impõe $0 \le n < B$, concluímos que:

    $$
    B_{\max}(w) = \left(2^{w/2} - 1\right)^2
    $$

    Para $B = B_{\max}(w)$, todo o $n$ satisfaz $n < (2^{w/2} - 1)^2$, logo o ciclo termina com $s \le (2^{w/2} - 1)^2 < 2^w - 1$ sem nunca atingir error.
    Para $B = B_{\max}(w) + 1$, o valor $n = (2^{w/2} - 1)^2$ passa a ser possivel; o ciclo executa exatamente $2^{w/2} - 2$ iterações até atingir $s = (2^{w/2} - 1)^2 = n$, entra novamente na guarda $s \le n$ e tenta calcular $s' = 2^w > 2^w - 1$, atingindo error.

    Comecemos por considerar o mesmo programa implementado em Python. Executamos para $0 \leq n < 2^w$ e confirmamos os valores:
    """)
    return


@app.cell
def _(B_max):
    # simular o mesmo programa (ver célula de introdução) em python puro. parametrizamos n e w.
    def sim_prog(n, w):
        L = (1 << w) - 1
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            if s + t > L:
                return None
            s = s + t
        return r

    def run_sim(ws=(2, 4, 6, 8, 10, 12)):
        rows = []
        for w in ws:
            ok_sqrt = True
            first_ovf = None
            for n in range(1 << w):
                r = sim_prog(n, w)
                if r is None:
                    if first_ovf is None:
                        first_ovf = n
                elif r != math.isqrt(n):
                    ok_sqrt = False
            b = B_max(w)
            rows.append(
                {
                    "w": w,
                    "L = 2^w - 1": (1 << w) - 1,
                    "B_max(w)": b,
                    "Menor n c/ overflow": first_ovf,
                    "B_max == menor n": first_ovf == b,
                    "isqrt ok": ok_sqrt,
                }
            )
        return rows

    mo.ui.table(run_sim())
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Como vimos em R2, o Spacer não escala em BitVec para $w \ge 6$ e devolve unknown em Int devido à não-linearidade. Então, em vez de pedir ao Spacer, propomos uma interpretação candidata $M$ em Int para o sistema chcs_pre e provamos com o Z3 que, após substituição, todas as cláusulas são válidas (negação é unsat):

    Começamos com o invariante de ciclo que relaciona as variáveis de cada iteração
    $$
    \mathsf{inv} := (0 \leq n < B) \land (r \geq 0) \land (t = 2r + 1) \land (s = (r + 1)^2) \land (r^2 \leq n)
    $$
    Fazemos uma conjunção em cada local do chcs_pre com as guardas que dão entrada:
    - `system`: `True`
    - `do`: $\mathsf{inv}$
    - `body`: $\mathsf{inv} \land (s \leq n) \land (s + t + 2 \leq 2^w - 1)$
    - `stop`: $\mathsf{inv} \land (s > n)$
    - `error`: `False`

    A condição de stop deixa provada a correção parcial.

    Adicionalmente, para provar que $B_{max}(w) + 1$ é inseguro, nós fazemos o traço de system até error com bounded model checking.
    """)
    return


@app.cell
def _():
    def cand_pre(cfa):
        def inv(vs):
            n, r, s, t = vs
            return And(
                n >= 0,
                n < cfa.B,
                r >= 0,
                t == 2 * r + 1,
                s == (r + 1) * (r + 1),
                r * r <= n,
            )

        return {
            "system": lambda vs: BoolVal(True),
            "do": inv,
            "body": lambda vs: And(
                inv(vs), vs[2] <= vs[0], vs[2] + vs[3] + 2 <= cfa.L
            ),
            "stop": lambda vs: And(inv(vs), vs[2] > vs[0]),
            "error": lambda vs: BoolVal(False),
        }

    def check_trace(cfa, tr):
        if not tr or tr[0][0] != cfa.INIT_LOC or tr[-1][0] != cfa.ERROR_LOC:
            return False
        for (o, s0), (d, s1) in zip(tr, tr[1:]):
            if (o, d) not in cfa.edges:
                return False
            c0 = [cfa._c(v) for v in s0]
            c1 = [cfa._c(v) for v in s1]
            s = Solver()
            s.add(cfa.T(o, c0, c1), cfa.sw(o, d, c1))
            if s.check() != sat:
                return False
        return True

    return cand_pre, check_trace


@app.cell
def _(B_max, bmc_err, cand_pre, chcs_pre, check_interp, check_trace, spacer):
    def run_r3(ws=(2, 4, 6, 8, 10, 12), timeout=5000):
        rows = []
        tr_ex = None
        for w in ws:
            b = B_max(w)

            cfa_ok = CFA(w, b, "Int")
            ok_safe, _ = check_interp(
                cfa_ok, "pre", cand_pre(cfa_ok), True, timeout
            )

            cfa_bad = CFA(w, b + 1, "Int")
            st_sp, _ = (
                spacer(chcs_pre(cfa_bad, post=False), timeout)
                if w <= 6
                else ("-", None)
            )
            tr = bmc_err(cfa_bad)
            ok_tr = check_trace(cfa_bad, tr)
            if w == 4:
                tr_ex = tr

            rows.append(
                {
                    "w": w,
                    "B_max": b,
                    "Seguro (M valido)": ok_safe,
                    "B_max + 1": b + 1,
                    "Spacer LIA (B+1)": st_sp,
                    "n do erro": tr[1][1][0] if tr else None,
                    "Passos ate error": len(tr) - 1 if tr else None,
                    "Traco CFA valido": ok_tr,
                }
            )
        return rows, tr_ex

    rows_r3, tr_w4 = run_r3()
    mo.ui.table(rows_r3)
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Extensão bônus escala ($w =  32, 64$)
    Como com esté método só precisamos verificar 8 fórmulas SMT sem quantificadores (ao invés de explorar o espaço como em R2). Podemos verificar tamém para valores de $w$ maiores com facilidade.
    """)
    return


@app.cell
def _(B_max, cand_pre, check_interp):
    def run_32_64(ws=(16, 32, 64), timeout=5000):
        rows = []
        for w in ws:
            cfa = CFA(w, B_max(w), "Int")
            t0 = time.perf_counter()
            ok, _ = check_interp(cfa, "pre", cand_pre(cfa), True, timeout)
            rows.append(
                {
                    "w": w,
                    "B_max(w)": cfa.B,
                    "Seguro (M valido)": ok,
                    "Tempo (s)": round(time.perf_counter() - t0, 3),
                }
            )
        return rows

    mo.ui.table(run_32_64())
    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## R4

    Definimos a função de ranking linear:

    $$
    \rho(X) = n - s
    $$

    A demonstração segue pelo fato de que os inteiros são bem-fundados:
    - Quando a guarda do ciclo se verifica, temos $s \leq n$, o que implica que $n - s \geq 0$.
    - Sendo $n', s'$ os valores das variáveis numa iteração à frente, como $t \geq 1$, temos $\rho(X') = n - (s + t  +2) = \rho(X) - (t + 2) < \rho(X)$.

    Portanto, podemos concluir que o ciclo deve abandonar a guarda num número finito  de loops. Como já provamos a correção parcial (i.e., o estado `error` é inacessível), fica provada a correção total do programa.

    Como a terminação não depende da pós quadrática, podemos resolver pelo spacer sem ter os problemas que tivemos com aritmética não-linear.

    Ademais confirmamos com o Z3 invariante que definimos em R3 implicam as duas condições necessárias de $\rho$.
    """)
    return


@app.cell
def _(cand_pre):
    def rho(X):
        n = X[0]
        s = X[2]
        return n - s

    def _term_bodies(cfa, M):
        X, X_ = cfa.X, cfa.X_
        n, _, s, _ = X
        cs = [("init->system", Implies(BoolVal(True), M["system"](X)))]
        for o, d in [("system", "do"), ("do", "body"), ("body", "do")]:
            c = Implies(
                And(cfa.T(o, X, X_), cfa.sw(o, d, X_), M[o](X)), M[d](X_)
            )
            cs.append((f"{o}->{d}", c))
        cs.append(
            (
                "rho>=0",
                Implies(And(M["do"](X), s <= n, rho(X) < 0), BoolVal(False)),
            )
        )
        cs.append(
            (
                "rho'<rho",
                Implies(
                    And(
                        M["do"](X),
                        s <= n,
                        cfa.T("body", X, X_),
                        rho(X_) >= rho(X),
                    ),
                    BoolVal(False),
                ),
            )
        )
        return cs

    def chcs_term(cfa):
        locs = ["system", "do", "body"]
        sorts = [cfa.sort] * 4 + [BoolSort()]
        F = {l: Function(f"T_{l}", *sorts) for l in locs}
        M = {l: (lambda vs, f=f: f(*vs)) for l, f in F.items()}
        cls = [(k, ForAll(cfa.X + cfa.X_, c)) for k, c in _term_bodies(cfa, M)]
        return {"cfa": cfa, "modo": "pre", "F": F, "clauses": cls}

    def check_term_model(sis, interp, timeout=5000):
        cfa = sis["cfa"]
        M = {
            l: (lambda vs, e=e: substitute(e, *zip(cfa.X, vs)))
            for l, e in interp.items()
        }
        for _, c in _term_bodies(cfa, M):
            s = Solver()
            s.set("timeout", timeout)
            s.add(Not(c))
            if s.check() != unsat:
                return False
        return True

    def check_term_r3(cfa, timeout=5000):
        X, X_ = cfa.X, cfa.X_
        n, _, s, _ = X
        inv_do = cand_pre(cfa)["do"](X)
        goals = [
            Implies(And(inv_do, s <= n), rho(X) >= 0),
            Implies(
                And(inv_do, s <= n, cfa.T("body", X, X_)), rho(X_) < rho(X)
            ),
        ]
        for g in goals:
            sol = Solver()
            sol.set("timeout", timeout)
            sol.add(Not(g))
            if sol.check() != unsat:
                return False
        return True

    return chcs_term, check_term_model, check_term_r3


@app.cell
def _(B_max, chcs_term, check_term_model, check_term_r3, spacer):
    def run_r4(ws=(2, 4, 6, 8, 12, 32, 64), timeout=5000):
        rows = []
        for w in ws:
            cfa = CFA(w, B_max(w), "Int")
            sis = chcs_term(cfa)
            t0 = time.perf_counter()
            st, res = spacer(sis, timeout)
            dt = time.perf_counter() - t0
            ok_sp = (
                check_term_model(sis, res, timeout) if st == "sat" else False
            )
            ok_r3 = check_term_r3(cfa, timeout)
            rows.append(
                {
                    "w": w,
                    "B_max(w)": cfa.B,
                    "Spacer CHC": st,
                    "Modelo CHC valido": ok_sp,
                    "Inv R3 valido": ok_r3,
                    "Tempo (s)": round(dt, 3),
                    "P_do (Spacer)": str(
                        # assistência de LLM: para simplificar as fórmulas
                        # https://share.gemini.google/r5GF6Qgvjady
                        Then("qe", "ctx-solver-simplify")(res["do"]).as_expr()
                    )
                    if st == "sat"
                    else "",
                }
            )
        return rows

    mo.ui.table(run_r4())
    return


if __name__ == "__main__":
    app.run()
