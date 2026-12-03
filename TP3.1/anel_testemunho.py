# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    from itertools import combinations
    from collections import deque


@app.cell(hide_code=True)
def _():
    mo.md(r'''
    # TP3 — Exercício 1: Exclusão mútua num anel com testemunho

    ## Alínea 1 — o SFOTS $\Sigma=\langle \mathsf{X},\mathsf{I},\mathsf{T},\mathsf{E}\rangle$

    **Variáveis.** Para cada processo $i\in\{0,\dots,N-1\}$ há três variáveis
    $w_i$ (à espera), $c_i$ (na secção crítica) e $t_i$ (tem o testemunho).
    Nos nomes do código: `w0, c0, t0, w1, c1, t1, ...`.

    **Representação.** Como o `pdr_lia.py` (alínea 3) só aceita variáveis `Int`, cada booleano é um
    `Int` restringido a $\{0,1\}$ (`1` = verdadeiro). A restrição de domínio
    $\mathsf{dom}(X)\equiv\bigwedge_v 0\le v\le 1$ está **dentro de $\mathsf{T}$**, aplicada a $X$ e a $X'$,
    para valer em **todos** os ramos que escrevem em $X'$. Como a $k$-indução parte de estados
    arbitrários, sem isto veria estados com, por exemplo, $w_i=5$.

    **Representação do SFOTS.** Segue o padrão dos notebooks do capítulo 3: `estado(tag)` devolve um
    dicionário `{nome: variável z3}`, e `I`, `E` são funções `estado -> fórmula`, `T` é uma função
    `(estado, estado') -> fórmula`. Assim os predicados podem ser instanciados sobre quaisquer cópias
    $X_0,\dots,X_k$ das variáveis (BMC, $k$-indução, interpolantes).

    **Transições.** Move-se um único processo $i$ (com $j=i+1 \bmod N$), por uma das regras:

    | regra | condição | efeito |
    |---|---|---|
    | pedir | $\neg w_i\land\neg c_i$ | $w_i'=1$ |
    | entrar | $w_i\land t_i$ | $w_i'=0,\ c_i'=1$ |
    | sair | $c_i$ | $c_i'=0,\ t_i'=0,\ t_j'=1$ |
    | passar | $\neg w_i\land\neg c_i\land t_i$ | $t_i'=0,\ t_j'=1$ |
    | regenerar (opcional) | $w_i\land\neg t_i$ | $t_i'=1$ |

    Todas as variáveis que a regra não altera mantêm o valor (função `muda`).
    Com $N\ge 2$ tem-se $j\neq i$; por isso exigimos $N\ge2$.
    
    ''')


@app.cell
def _():
    class SFOTS:
        """⟨X, I, T, E⟩.  X: lista de nomes das variáveis.
        I, E: estado -> fórmula ;  T: (estado, estado') -> fórmula.
        `regras(s, t)` lista (regra, processo, fórmula) para o BMC (alínea 4)."""

        def __init__(self, N, X, I, T, E, regras, dom, regenera):
            self.N,self.X=N,X
            self.I,self.T,self.E=I,T,E
            self.regras, self.dom, self.regenera=regras, dom, regenera
            self.x=self.estado("x") #vetor x
            self.x_=self.estado("x_") #vetor x'(cópia)

        def estado(self, tag):
            """Uma cópia das vars de estado: {nome:Int Z3}"""
            return {v: z3.Int(f"{v}_{tag}") for v in self.X}

        def subst(self,f,de,para):
            """Substitui as vars de estado `de` por `para` na fórmula `f`."""
            return z3.substitute(f, *[(de[v], para[v]) for v in self.X])

    def anel(N, regenera=False):
        """SFOTS do anel com N processos (N>=2), regenera=True junta a regra 'regenerar'."""
        assert N >= 2, "precisa pelo menos dois processos"
        X=[f"{p}{i}" for i in range(N) for p in "wct"] #w0,c0,t0,w1,c1,t1 etc

        def dom(s):
            return z3.And([z3.And(s[v] >= 0, s[v] <= 1) for v in X])

        def I(s):
            return z3.And([s[f"w{i}"]==0 for i in range(N)]
                          + [s[f"c{i}"]==0 for i in range(N)]
                          + [s[f"t{i}"]==1 for i in range(N)])

        def E(s):
            return z3.Or([z3.And(s[f"c{i}"] == 1, s[f"c{j}"] == 1)
                          for i, j in combinations(range(N), 2)])

        def muda(s,t,novo):
            """As vars em novo ficam com esse valor, as outras mantem"""
            return z3.And([t[v]==(novo[v] if v in novo else s[v]) for v in X])

        def regras(s,t):
            r=[]
            for i in range(N):
                j=(i+1) % N
                w,c,tk,tj= f"w{i}", f"c{i}", f"t{i}", f"t{j}"
                inativo= z3.And(s[w]==0, s[c]==0)

                #pedir
                r.append(("pedir", i, z3.And(inativo, t[w]==1, muda(s,t,{w:1}))))
                #entrar
                r.append(("entrar", i , z3.And(s[w]==1, s[tk]==1, muda(s,t,{w:0,c:1}))))
                #sair
                r.append(("sair", i, z3.And(s[c]==1, muda(s,t,{c:0,tk:0,tj:1}))))
                #passar
                r.append(("passar", i, z3.And(inativo, s[tk]==1, muda(s,t,{tk:0,tj:1}))))
                #regenerar
                if regenera:
                    r.append(("regenerar", i, z3.And(s[w]==1, s[tk]==0, muda(s,t,{tk:1}))))
            return r

        def T(s,t):
            return z3.And(dom(s), dom(t), z3.Or([f for (_,_,f) in regras(s,t)]))

        return SFOTS(N, X, I, T, E, regras, dom, regenera)

    return (anel,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ###Testes alínea 1
    Usado com recurso a LLM, pedi para gerar os testes.

    **a) testes básicos com Z3**: : $\mathsf{I}$ é satisfazível, $\mathsf{I}\land\mathsf{E}$ é `unsat`,
    há transições a partir de $\mathsf{I}$, e a regra *regenerar* só existe com `regenera=True`.

     **(b) Referência independente.** Uma pesquisa em largura em Python (sem Z3), com as regras
    escritas à parte, calcula os estados acessíveis. Verifica-se que:
    * para cada estado acessível, os sucessores segundo o $\mathsf{T}$ do Z3 são **exatamente** os da
      pesquisa em Python (conjuntos iguais);
    * a versão segura nunca atinge $\mathsf{E}$ e a variante com regeneração atinge.
    """)


@app.cell
def _():
    def sucessores_py(est, N, regenera):
        """Sucessores de um estado, em Python puro. est = tuplo de N tuplos (w, c, t)."""
        res = set()
        for i in range(N):
            j = (i + 1) % N
            w, c, t = est[i]

            def com(mud):
                e = [list(p) for p in est]
                for (k, pos), v in mud.items():
                    e[k][pos] = v
                return tuple(tuple(p) for p in e)

            if w == 0 and c == 0:                                   #pedir
                res.add(com({(i, 0): 1}))
            if w == 1 and t == 1:                                   #entrar
                res.add(com({(i, 0): 0, (i, 1): 1}))
            if c == 1:                                              #sair
                res.add(com({(i, 1): 0, (i, 2): 0, (j, 2): 1}))
            if w == 0 and c == 0 and t == 1:                        #passar
                res.add(com({(i, 2): 0, (j, 2): 1}))
            if regenera and w == 1 and t == 0:                      #regenerar
                res.add(com({(i, 2): 1}))
        return res

    def bfs_ref(N, regenera=False):
        """Estados acessíveis (pesquisa em largura) e se algum é de erro (>= 2 em secção crítica)."""
        ini = tuple((0, 0, 1 if i == 0 else 0) for i in range(N))
        vistos, fila = {ini}, deque([ini])
        while fila:
            e = fila.popleft()
            for f in sucessores_py(e, N, regenera):
                if f not in vistos:
                    vistos.add(f)
                    fila.append(f)
        erro = any(sum(p[1] for p in e) >= 2 for e in vistos)
        return vistos, erro

    return bfs_ref, sucessores_py


@app.cell
def _(anel, bfs_ref, sucessores_py):
    def _sat(*fs):
        s = z3.Solver()
        s.add(*fs)
        return s.check() == z3.sat

    def _valores(S, est):
        """estado em Python (tuplo de tuplos) -> dicionário de valores para as variáveis de S."""
        return {f"{p}{i}": est[i][k] for i in range(S.N) for k, p in enumerate("wct")}

    def _sucessores_z3(S, est):
        """Todos os y tais que T(est, y), enumerados com o Z3 (cláusulas de bloqueio)."""
        y = S.estado("y")
        sol = z3.Solver()
        v = _valores(S, est)
        s0 = {n: z3.IntVal(v[n]) for n in S.X}
        sol.add(S.T(s0, y))
        res = set()
        while sol.check() == z3.sat:
            m = sol.model()
            val = {n: m.eval(y[n], model_completion=True).as_long() for n in S.X}
            res.add(tuple(tuple(val[f"{p}{i}"] for p in "wct") for i in range(S.N)))
            sol.add(z3.Or([y[n] != val[n] for n in S.X]))
        return res

    #(a) testes mais simples
    for _N in (2, 3, 4, 5):
        for _reg in (False, True):
            _S = anel(_N, _reg)
            assert len(_S.X) == 3 * _N
            assert _sat(_S.I(_S.x)), "I tem de ser satisfazível"
            assert not _sat(_S.I(_S.x), _S.E(_S.x)), "I ∧ E tem de ser unsat"
            assert _sat(_S.I(_S.x), _S.T(_S.x, _S.x_)), "tem de haver transição a partir de I"
            _nomes = {n for (n, _, _) in _S.regras(_S.x, _S.x_)}
            assert ("regenerar" in _nomes) == _reg
    #estados fora de {0,1} não têm transições
    _S = anel(2)
    assert not _sat(_S.T(_S.x, _S.x_), _S.x["w0"] == 5)
    assert not _sat(_S.T(_S.x, _S.x_), _S.x_["t1"] == 2)

    #(b) comparação com a referência em Python
    _linhas = []
    for _N in (2, 3):
        for _reg in (False, True):
            _S = anel(_N, _reg)
            _acess, _erro = bfs_ref(_N, _reg)
            for _e in _acess:
                assert _sucessores_z3(_S, _e) == sucessores_py(_e, _N, _reg), \
                    f"T difere da referência em {_e} (N={_N}, regenera={_reg})"
            assert _erro == _reg, "só a variante com regeneração deve ser insegura"
            _linhas.append(f"| {_N} | {'sim' if _reg else 'não'} | {len(_acess)} | "
                           f"{'inseguro' if _erro else 'seguro'} |")

    mo.md(" **Testes da alínea 1 passaram.**\n\n"
          "| N | regenera | estados acessíveis | resultado (BFS) |\n|---|---|---|---|\n"
          + "\n".join(_linhas))


if __name__ == "__main__":
    app.run()
