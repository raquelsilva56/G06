# /// script
# dependencies = ["marimo", "z3-solver", "pytest"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    import time
    from itertools import combinations
    from collections import deque
    import sysconfig
    sysconfig.get_config_vars()


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    # TP3 — Exercício 1: Exclusão mútua num anel com testemunho

    ## Metodologia e fontes

    1. **Modelação (alínea 1).** Modelei o sistema como um SFOTS com a mesma estrutura dos
       notebooks do capítulo 3 (`estado(tag)`, e `I`, `T`, `E` como funções sobre estados). Para ter uma
       verificação independente do `T` do Z3, escrevi à parte uma **referência em Python** (pesquisa em
       largura) e comparei os sucessores de todos os estados acessíveis.
    2. **$k$-indução (alínea 2).** Implementei as condições do caso base e do passo e analisei o contra-exemplo
       ao passo para perceber *porquê* falha: o estado inicial do contra-exemplo viola factos
       (um só testemunho; $c_i\to t_i$) que nenhuma regra escreve.
    3. **PDR, interpolantes e Spacer (alínea 3).** Traduzi o SFOTS para um CFA com três ramos
       (`system→do`, `do→do`, `do→error`) para reutilizar o PDR do repositório, e implementei o algoritmo dos
       interpolantes. Cada invariante devolvido é verificado à parte com `e_invariante`, e cada veredito é
       comparado com a pesquisa em largura.
    4. **BMC (alínea 4)** com identificação da regra e do processo em cada passo, e uma função `e_traco` que
       confirma que o traço é mesmo um traço do sistema.
    5. **Comparação (alínea 5) e bónus.** Medi os tempos para $N$ crescente (incluindo onde cada algoritmo
       deixa de responder) e escrevi o invariante à mão para a $k$-indução reforçada.
    6. **Testes.** Todas as funções `test_*` correm com `pytest anel_testemunho.py`.

    **Recursos utilizados** (do material da UC):

    * **Enunciado** (`anel_testemunho_enunciado.py`): sistema, regras, interface pedida
      (`anel`, `k_inducao`, `itp_mc`, `e_invariante`, `bmc`) e extensões opcionais.
    * **Notebooks do capítulo 3** (`cap3_sfots.py`, `cap3_inducao.py`, `cap3_fots_bmc.py`): estrutura do SFOTS,
      $k$-indução e BMC.
    * **Repositório da UC**:
      * pdr_lia.py: as classes `CFA` e `PDR` e as funções `spacer` e `e_modelo` são **usadas tal como estão**
        (carregadas com `app.run()`); a única parte minha é a tradução do SFOTS para o CFA (`ViaCFA`);
      * cap4_1_mc_interpolantes.py: o algoritmo de *model-checking* com interpolantes e invariantes
        (passos 1–6 e rotina do majorante) e as funções auxiliares `free_vars`, `tem_quantificadores`
        e `simplifica`, que adaptei para a classe `Interpolantes`;
      * Cap4_Verificacao_de_Modelos_parte1–3.md: $k$-invariantes e invariantes relativos, interpolantes,
        CFAs, PDR, CHCs e o exemplo do barqueiro (que serviu de modelo para o sistema de CHCs de `e_invariante`).
    * **Ficha da TP**: foi usada para a função de interpolantes.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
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
    """)


@app.class_definition
class SFOTS:
    """SFOTS ⟨X, I, T, E⟩ (classe base). X: lista de nomes das variáveis.
    I, E: estado -> fórmula ;  T: (estado, estado') -> fórmula.
    Um estado é um dicionário {nome: variável z3}; `estado(tag)` cria uma cópia de X"""

    X: list

    def estado(self, tag):
        return {v: z3.Int(f"{v}_{tag}") for v in self.X}

    def subst(self, f, de, para):
        """substitui as variáveis do estado `de` pelas do estado `para` em f"""
        return z3.substitute(f, *[(de[v], para[v]) for v in self.X])

    def I(self, s):
        raise NotImplementedError

    def T(self, s, t):
        raise NotImplementedError

    def E(self, s):
        raise NotImplementedError


app._unparsable_cell(
    """
    class Anel(SFOTS):
        \"\"\"SFOTS do anel com N processos (N >= 2). regenera=True junta a regra 'regenerar'\"\"\"

        def __init__(self, N, regenera=False):
            assert N >= 2, #precisa pelo menos 2 processos
            self.N, self.regenera = N, regenera
            self.X = [f\"{p}{i}\" for i in range(N) for p in \"wct\"]   #w0,c0,t0,w1 etc
            self.x = self.estado(\"x\")      #o vetor X
            self.x_ = self.estado(\"xp\")    #o vetor X' (clone)

        def dom(self, s):
            #todas as vars em {0,1}
            return z3.And([z3.And(s[v] >= 0, s[v] <= 1) for v in self.X])

        def I(self, s):
            N = self.N
            return z3.And([s[f\"w{i}\"] == 0 for i in range(N)]
                          + [s[f\"c{i}\"] == 0 for i in range(N)]
                          + [s[\"t0\"] == 1]
                          + [s[f\"t{i}\"] == 0 for i in range(1, N)])

        def E(self, s):
            return z3.Or([z3.And(s[f\"c{i}\"] == 1, s[f\"c{j}\"] == 1)
                          for i, j in combinations(range(self.N), 2)])

        def muda(self, s, t, novo):
            \"\"\"as variáveis em `novo` ficam com esse valor; todas as outras mantêm-se\"\"\"
            return z3.And([t[v] == (novo[v] if v in novo else s[v]) for v in self.X])

        def regras(self, s, t):
            \"\"\"lista (regra, processo, fórmula), serve o BMC da alínea 4\"\"\"
            r = []
            for i in range(self.N):
                j = (i + 1) % self.N
                w, c, tk, tj = f\"w{i}\", f\"c{i}\", f\"t{i}\", f\"t{j}\"
                inativo = z3.And(s[w] == 0, s[c] == 0)
                r.append((\"pedir\", i, z3.And(inativo, self.muda(s, t, {w: 1}))))
                r.append((\"entrar\", i, z3.And(s[w] == 1, s[tk] == 1,
                                              self.muda(s, t, {w: 0, c: 1}))))
                r.append((\"sair\", i, z3.And(s[c] == 1,
                                            self.muda(s, t, {c: 0, tk: 0, tj: 1}))))
                r.append((\"passar\", i, z3.And(inativo, s[tk] == 1,
                                              self.muda(s, t, {tk: 0, tj: 1}))))
                if self.regenera:
                    r.append((\"regenerar\", i, z3.And(s[w] == 1, s[tk] == 0,
                                                     self.muda(s, t, {tk: 1}))))
            return r

        def T(self, s, t):
            return z3.And(self.dom(s), self.dom(t),
                          z3.Or([f for (_, _, f) in self.regras(s, t)]))
    """,
    name="*Anel",
)


@app.cell
def _(Anel):
    def anel(N, regenera=False):
        """nome pedido no enunciado (R1): devolve o SFOTS do anel"""
        return Anel(N, regenera)

    return (anel,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Referência independente

    A classe `ReferenciaPython` repete as regras **sem Z3**, sobre estados em tuplos
    `((w,c,t),...)`, e faz uma pesquisa em largura dos estados acessíveis. Serve para
    testar o SFOTS e, nas alíneas seguintes, os algoritmos (o enunciado pede-o para $N\le 3$).
    """)


@app.class_definition
class ReferenciaPython:
    def __init__(self, N, regenera=False):
        self.N, self.regenera = N, regenera

    def inicial(self):
        return tuple((0, 0, 1 if i == 0 else 0) for i in range(self.N))

    def sucessores(self, est):
        N, res = self.N, set()
        for i in range(N):
            j = (i + 1) % N
            w, c, t = est[i]

            def com(mud):
                e = [list(p) for p in est]
                for (k, pos), v in mud.items():
                    e[k][pos] = v
                return tuple(tuple(p) for p in e)

            if w == 0 and c == 0:                                  #pedir
                res.add(com({(i, 0): 1}))
            if w == 1 and t == 1:                                  #entrar
                res.add(com({(i, 0): 0, (i, 1): 1}))
            if c == 1:                                             #sair
                res.add(com({(i, 1): 0, (i, 2): 0, (j, 2): 1}))
            if w == 0 and c == 0 and t == 1:                       #passar
                res.add(com({(i, 2): 0, (j, 2): 1}))
            if self.regenera and w == 1 and t == 0:               #regenerar
                res.add(com({(i, 2): 1}))
        return res

    def acessiveis(self):
        ini = self.inicial()
        vistos, fila = {ini}, deque([ini])
        while fila:
            for f in self.sucessores(fila.popleft()):
                if f not in vistos:
                    vistos.add(f)
                    fila.append(f)
        return vistos

    def e_erro(self, est):
        return sum(p[1] for p in est) >= 2

    def tem_erro(self):
        return any(self.e_erro(e) for e in self.acessiveis())

    def distancia_erro(self):
        """Nº mínimo de transições de I a um estado de erro (None se não há)"""
        ini = self.inicial()
        dist, fila = {ini: 0}, deque([ini])
        while fila:
            e = fila.popleft()
            if self.e_erro(e):
                return dist[e]
            for f in self.sucessores(e):
                if f not in dist:
                    dist[f] = dist[e] + 1
                    fila.append(f)
        return None


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Testes (pytest)

    Os testes são funções `test_*` do próprio notebook, por isso correm de duas formas:
    na linha de comandos com `pytest anel_testemunho.py` e na célula seguinte, que os executa e
    mostra o resultado.

    * `test_variaveis_e_dominio` — $3N$ variáveis; estados fora de $\{0,1\}$ não têm transições;
    * `test_inicial_e_erro` — $\mathsf{I}$ satisfazível e $\mathsf{I}\land\mathsf{E}$ `unsat`;
    * `test_regra_regenerar` — só existe com `regenera=True`;
    * `test_T_igual_a_referencia` — para cada estado acessível ($N=2,3$), os sucessores segundo o
      Z3 são exatamente os da referência;
    * `test_seguranca_bfs` — a versão segura não atinge $\mathsf{E}$, a variante com regeneração atinge.

    Gerados com ajuda de LLM.
    """)


@app.function
def sat(*fs):
    s = z3.Solver()
    s.add(*fs)
    return s.check() == z3.sat


@app.function
def sucessores_z3(S, est):
    y = S.estado("y")
    s0 = {f"{p}{i}": z3.IntVal(est[i][k])
          for i in range(S.N) for k, p in enumerate("wct")}
    sol = z3.Solver()
    sol.add(S.T(s0, y))
    res = set()
    while sol.check() == z3.sat:
        m = sol.model()
        val = {n: m.eval(y[n], model_completion=True).as_long() for n in S.X}
        res.add(tuple(tuple(val[f"{p}{i}"] for p in "wct") for i in range(S.N)))
        sol.add(z3.Or([y[n] != val[n] for n in S.X]))
    return res


@app.cell
def _(Anel):
    def test_variaveis_e_dominio():
        for N in (2, 3, 4):
            S = Anel(N)
            assert len(S.X) == 3 * N
        S = Anel(2)
        assert not sat(S.T(S.x, S.x_), S.x["w0"] == 5)
        assert not sat(S.T(S.x, S.x_), S.x_["t1"] == 2)

    return (test_variaveis_e_dominio,)


@app.cell
def _(anel):
    def test_inicial_e_erro():
        for N in (2, 3, 4, 5):
            for reg in (False, True):
                S = anel(N, reg)
                assert sat(S.I(S.x)), "I tem de ser satisfazível"
                assert not sat(S.I(S.x), S.E(S.x)), "I ∧ E tem de ser unsat"
                assert sat(S.I(S.x), S.T(S.x, S.x_)), "tem de haver transição a partir de I"

    return (test_inicial_e_erro,)


@app.cell
def _(Anel):
    def test_regra_regenerar():
        for N in (2, 3):
            for reg in (False, True):
                S = Anel(N, reg)
                nomes = {n for (n, _, _) in S.regras(S.x, S.x_)}
                assert ("regenerar" in nomes) == reg

    return (test_regra_regenerar,)


@app.cell
def _(Anel):
    def test_T_igual_a_referencia():
        for N in (2, 3):
            for reg in (False, True):
                S, R = Anel(N, reg), ReferenciaPython(N, reg)
                for e in R.acessiveis():
                    assert sucessores_z3(S, e) == R.sucessores(e), \
                        f"T difere da referência em {e} (N={N}, regenera={reg})"

    return (test_T_igual_a_referencia,)


@app.function
def test_seguranca_bfs():
    for N in (2, 3):
        assert not ReferenciaPython(N, False).tem_erro()
        assert ReferenciaPython(N, True).tem_erro()


@app.cell
def _(
    test_T_igual_a_referencia,
    test_inicial_e_erro,
    test_regra_regenerar,
    test_variaveis_e_dominio,
):
    _testes = [test_variaveis_e_dominio, test_inicial_e_erro, test_regra_regenerar,
               test_T_igual_a_referencia, test_seguranca_bfs]
    _linhas = []
    for _t in _testes:
        try:
            _t()
            _linhas.append(f"| `{_t.__name__}` | ✅ |")
        except AssertionError as _e:
            _linhas.append(f"| `{_t.__name__}` | ❌ {_e} |")
    _res = [f"| {N} | {'sim' if reg else 'não'} | {len(ReferenciaPython(N, reg).acessiveis())} | "
            f"{'inseguro' if ReferenciaPython(N, reg).tem_erro() else 'seguro'} |"
            for N in (2, 3) for reg in (False, True)]
    mo.md("| teste | resultado |\n|---|---|\n" + "\n".join(_linhas)
          + "\n\n| N | regenera | estados acessíveis | BFS |\n|---|---|---|---|\n"
          + "\n".join(_res))


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 2 — a $k$-indução falha

    A propriedade de segurança é $P\equiv\neg\mathsf{E}$. Como em `cap3_inducao.py`, para $k+1$ cópias
    $X^{(0)},\dots,X^{(k)}$ as condições são todas por contradição (têm de ser `unsat`):

    * **(a)** para $j=0,\dots,k-1$: $\mathsf{I}(X^{(0)})\land\bigwedge_{i<j}\mathsf{T}(X^{(i)},X^{(i+1)})\land\neg P(X^{(j)})$
    * **(b) passo:** $\bigwedge_{i<k}\big(P(X^{(i)})\land\mathsf{T}(X^{(i)},X^{(i+1)})\big)\land\neg P(X^{(k)})$

    A classe `KInducao` implementa-as. `k_inducao(S, k)` é o nome pedido no enunciado (R2): devolve o
    resultado do caso base, do passo e, se o passo falhar, o contra-exemplo (a sequência de $k+1$ estados).
    O argumento opcional `reforco` serve o bónus (propriedade reforçada com um invariante).
    """)


@app.function
def unsat(*fs):
    s = z3.Solver()
    s.add(*fs)
    return s.check() == z3.unsat


@app.function
def valores(S, m, est):
    """estado z3 + modelo -> dicionário {nome: int}"""
    return {v: m.eval(est[v], model_completion=True).as_long() for v in S.X}


@app.function
def para_tuplo(S, d):
    """dicionário de valores -> tuplo ((w,c,t), ...), o formato da ReferenciaPython"""
    return tuple((d[f"w{i}"], d[f"c{i}"], d[f"t{i}"]) for i in range(S.N))


@app.class_definition
class KInducao: #da ficha tp, e do repositório (cap3_inducao.py)
    def __init__(self, S, reforco=None):
        self.S = S
        self.reforco = reforco

    def P(self, s):
        p = z3.Not(self.S.E(s))
        return p if self.reforco is None else z3.And(p, self.reforco(s))

    def base(self, k):
        """lista de k booleanos: a condição (a) com j = 0..k-1 é unsat?"""
        S = self.S
        X = [S.estado(f"k{i}") for i in range(k + 1)]
        return [unsat(S.I(X[0]), *[S.T(X[i], X[i + 1]) for i in range(j)], z3.Not(self.P(X[j])))
                for j in range(k)]

    def passo(self, k):
        S = self.S
        X = [S.estado(f"k{i}") for i in range(k + 1)]
        s = z3.Solver()
        s.add(*[self.P(X[i]) for i in range(k)], *[S.T(X[i], X[i + 1]) for i in range(k)],
              z3.Not(self.P(X[k])))
        if s.check() == z3.unsat:
            return True, None
        m = s.model()
        return False, [valores(S, m, x) for x in X]

    def resultado(self, k):
        b = self.base(k)
        ok, cex = self.passo(k)
        return {"k": k, "base": b, "passo": ok, "provado": all(b) and ok, "contra_exemplo": cex}


@app.function
def k_inducao(S, k, reforco=None):
    """R2: resultado do caso base e do passo indutivo (e contra-exemplo ao passo, se falhar)"""
    return KInducao(S, reforco).resultado(k)


@app.function
def mostra_estados(S, estados):
    """tabela markdown: um estado por linha, 'wct' por processo (ex.: 011 = só c e t a 1)"""
    cab = "| i | " + " | ".join(f"P{i}" for i in range(S.N)) + " | nº de testemunhos |\n"
    cab += "|---|" + "---|" * (S.N + 1) + "\n"
    lin = []
    for i, d in enumerate(estados):
        cols = " | ".join(f"{d[f'w{p}']}{d[f'c{p}']}{d[f't{p}']}" for p in range(S.N))
        lin.append(f"| {i} | {cols} | {sum(d[f't{p}'] for p in range(S.N))} |")
    return cab + "\n".join(lin)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### O contra-exemplo ao passo indutivo

    Cada linha é um estado, em cada processo `wct` diz se está à espera (`w`), na secção crítica (`c`)
    e com o testemunho (`t`). Por exemplo, `011` é "na secção crítica e com o testemunho".
    """)


@app.cell
def _():
    k_ui = mo.ui.slider(1, 6, value=2, label="k", show_value=True)
    k_ui
    return (k_ui,)


@app.cell
def _(Anel, k_ui):
    _S = Anel(3)
    _r = k_inducao(_S, k_ui.value)
    _R = ReferenciaPython(3).acessiveis()
    if _r["provado"]:
        _txt = f"**Provado por {k_ui.value}-indução.**"
    else:
        _cex = _r["contra_exemplo"]
        _ini = para_tuplo(_S, _cex[0])
        _txt = (f"**{k_ui.value}-indução de $\\neg\\mathsf{{E}}$ para $N=3$.** Caso base `unsat` (a): "
                f"`{_r['base']}`. Passo `{'unsat' if _r['passo'] else 'sat'}`.\n\n"
                + mostra_estados(_S, _cex)
                + f"\n\nO primeiro estado do contra-exemplo tem **{sum(_cex[0][f't{p}'] for p in range(3))} "
                  f"testemunho(s)**; satisfaz o invariante \"1 testemunho e $c_i\\to t_i$\": "
                  f"**{invariante_a_mao_py(_ini)}**; está nos estados acessíveis: **{_ini in _R}**.")
    mo.md(_txt)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Porque é que o contra-exemplo não é acessível.** Da secção *Contexto*:

    1. **há sempre exatamente um testemunho** ($t_0+\dots+t_{N-1}=1$);
    2. **quem está na secção crítica tem o testemunho** ($c_i\to t_i$).

    Ambos valem em $\mathsf{I}$ e são preservados por todas as regras, por isso valem em todos os estados
    acessíveis (é o que verifica `test_invariante_a_mao`). Mas a $k$-indução parte de **estados arbitrários**
    com $\neg\mathsf{E}$, e aí há estados que os violam: por exemplo, um processo na secção crítica *sem* o
    testemunho (`010`) e outro à espera *com* ele (`101`). O segundo entra e fica-se com $c_i\land c_j$,
    um estado de erro, a partir de um estado sem erro que nunca se atinge desde $\mathsf{I}$.

    Para $N=3$ a prova falha para **todos os $k$ testados (1 a 10)**: os estados com mais do que um
    testemunho podem ficar a rodar no anel durante tanto tempo quanto se queira antes do erro, logo há sempre
    um prefixo de $k$ estados sem erro. Para $N=2$ a cadeia é curta e a prova só passa com $k=5$.
    """)


@app.function
def invariante_a_mao_py(est):
    """o invariante do argumento informal, sobre um estado ((w,c,t), ...)"""
    return sum(p[2] for p in est) == 1 and all(p[1] == 0 or p[2] == 1 for p in est)


@app.cell
def _(Anel):
    def test_k_inducao_falha_N3():
        S = Anel(3)
        R = ReferenciaPython(3).acessiveis()
        for k in range(1, 7):
            r = k_inducao(S, k)
            assert all(r["base"]), "o caso base tem de ser unsat: o sistema é seguro"
            assert not r["passo"] and not r["provado"], f"a {k}-indução devia falhar para N=3"
            cex = r["contra_exemplo"]
            assert len(cex) == k + 1
            #o contra-exemplo é uma cadeia de transições válidas, sem erro até ao último estado
            for a, b in zip(cex, cex[1:]):
                assert para_tuplo(S, b) in ReferenciaPython(3).sucessores(para_tuplo(S, a))
            assert all(not ReferenciaPython(3).e_erro(para_tuplo(S, d)) for d in cex[:-1])
            assert ReferenciaPython(3).e_erro(para_tuplo(S, cex[-1]))
            #começa num estado inacessível, que viola o invariante "1 testemunho e c_i → t_i"
            assert para_tuplo(S, cex[0]) not in R
            assert not invariante_a_mao_py(para_tuplo(S, cex[0]))

    return


@app.cell
def _(Anel):
    def test_k_inducao_N2():
        S = Anel(2)
        for k in range(1, 5):
            assert not k_inducao(S, k)["passo"]
        assert k_inducao(S, 5)["provado"]

    return


@app.function
def test_invariante_a_mao():
    """o invariante informal vale em todos os estados acessíveis (BFS)"""
    for N in (2, 3, 4):
        for est in ReferenciaPython(N).acessiveis():
            assert invariante_a_mao_py(est)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 3 — PDR, interpolantes e Spacer

    ### Verificação independente de um invariante

    `e_invariante(S, inv)` recebe uma fórmula `inv` nas variáveis `S.x` e verifica, só com o Z3 (sem nenhum
    dos algoritmos abaixo), os três testes de insatisfazibilidade do enunciado:

    $$\mathsf{I}\land\neg\mathsf{inv}\qquad\mathsf{inv}\land\mathsf{T}\land\neg\mathsf{inv}'\qquad\mathsf{inv}\land\mathsf{E}$$
    """)


@app.function
def e_invariante(S, inv):
    """R3: `inv` é um invariante indutivo que separa I de E? Devolve {condição: bool}"""
    x, y = S.x, S.x_
    invp = S.subst(inv, S.x, S.x_)
    return {"I ∧ ¬inv": unsat(S.I(x), z3.Not(inv)),
            "inv ∧ T ∧ ¬inv'": unsat(inv, S.T(x, y), z3.Not(invp)),
            "inv ∧ E": unsat(inv, S.E(x))}


@app.function
def inv_a_mao(S):
    """o invariante do argumento informal: um só testemunho, e c_i → t_i"""
    x = S.x
    return z3.And(z3.Sum([x[f"t{i}"] for i in range(S.N)]) == 1,
                  *[z3.Implies(x[f"c{i}"] == 1, x[f"t{i}"] == 1) for i in range(S.N)],
                  S.dom(x))


@app.function
def dimensao(f):
    """nr de predicados atómicos distintos de uma fórmula (medida de tamanho dos invariantes)"""
    vistos, atomos = set(), set()

    def v(g):
        if g.get_id() in vistos:
            return
        vistos.add(g.get_id())
        if z3.is_app(g) and g.decl().kind() in (z3.Z3_OP_AND, z3.Z3_OP_OR, z3.Z3_OP_NOT,
                                                  z3.Z3_OP_IMPLIES, z3.Z3_OP_ITE):
            for c in g.children():
                v(c)
        elif z3.is_bool(g) and not (z3.is_true(g) or z3.is_false(g)):
            atomos.add(g.get_id())

    v(z3.simplify(f))
    return len(atomos)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Tradução do SFOTS para o CFA do `pdr_lia.py`

    O `PDR` do repositório trabalha com um **CFA**: variáveis `Int` (`X`) e os seus clones (`X'`), e uma relação $\tau_{\ell,\ell'}(X,X')$ por ramo. Como diz o enunciado, o SFOTS cabe num CFA
    com um só local de trabalho `do`:

    | ramo | $\tau$ | significado |
    |---|---|---|
    | `system → do` | $\mathsf{I}(X')\land\mathsf{dom}(X')$ | inicialização |
    | `do → do` | $\mathsf{T}(X,X')$ | transição |
    | `do → error` | $\mathsf{E}(X)\land\mathsf{dom}(X)\land X'=X$ | guarda de erro |

    **Justificação.** O sistema de CHCs do `pdr_lia.py` é
    $\mathtt{True}\to P_{\mathsf{system}}$, $P_\ell\land\tau_{\ell,\ell'}\to P_{\ell'}$, $P_{\mathsf{error}}\to\mathtt{False}$.
    Com os três ramos acima ele é equivalente a: $\mathsf{I}\to P_{\mathsf{do}}$, $P_{\mathsf{do}}\land\mathsf{T}\to P_{\mathsf{do}}'$ e
    $P_{\mathsf{do}}\land\mathsf{E}\to P_{\mathsf{error}}$ (que é `False`), ou seja, $P_{\mathsf{do}}$ é exatamente um
    invariante indutivo que separa $\mathsf{I}$ de $\mathsf{E}$, e o sistema tem modelo sse $\Sigma$ é seguro.
    O domínio $\{0,1\}$ está em **todos** os ramos que escrevem em $X'$ (em `system → do` e, via $\mathsf{T}$, em
    `do → do`); em `do → error` só se lê $X$ e copia-se para $X'$, por isso põe-se $\mathsf{dom}(X)$ à entrada.

    O `pdr_lia.py` é um notebook marimo, por isso é carregado com `app.run()` (que devolve as suas definições:
    `PDR`, `CFA`, `spacer`, ...). Tem de estar na mesma pasta que este ficheiro.
    """)


@app.function
def carrega_pdr():
    """carrega as definições do pdr_lia.py: CFA, PDR, spacer, e_modelo, ..."""
    if not hasattr(carrega_pdr, "_defs"):
        import pdr_lia
        carrega_pdr._defs = pdr_lia.app.run()[1]
    return carrega_pdr._defs


@app.class_definition
class ViaCFA:
    """tradução SFOTS -> CFA e as duas formas de o resolver: o PDR didático e o Spacer"""

    def __init__(self, S):
        self.S = S
        self.defs = carrega_pdr()
        x = {v: z3.Int(v) for v in S.X}
        xp = {v: z3.Int(v + "'") for v in S.X}
        ramos = {("system", "do"): z3.And(S.I(xp), S.dom(xp)),
                 ("do", "do"): S.T(x, xp),
                 ("do", "error"): z3.And(S.E(x), S.dom(x), *[xp[v] == x[v] for v in S.X])}
        self.cfa = self.defs["CFA"](S.X, ramos, f"anel N={S.N} regenera={S.regenera}")

    def para_sfots(self, f):
        """fórmula nas Int(nome) do CFA -> fórmula nas variáveis S.x do SFOTS"""
        return z3.substitute(f, *[(z3.Int(v), self.S.x[v]) for v in self.S.X])

    def pdr(self, max_N=30, max_passos=3000):
        p = self.defs["PDR"](self.cfa, max_N=max_N, max_passos=max_passos)
        t0 = time.perf_counter()
        res, testemunha = p.resolve()
        tempo = time.perf_counter() - t0
        inv = self.para_sfots(testemunha["do"]) if res == "sat" else None
        return {"resultado": {"sat": "safe", "unsat": "unsafe", "unknown": "unknown"}[res],
                "tempo": tempo, "iteracoes": p.N, "lemas": len(p.lemas["do"]),
                "invariante": inv, "caminho": testemunha if res == "unsat" else None}

    def spacer(self, timeout_ms=60_000):
        t0 = time.perf_counter()
        res, inv = self.defs["spacer"](self.cfa, timeout_ms)
        tempo = time.perf_counter() - t0
        return {"resultado": {"sat": "safe", "unsat": "unsafe"}.get(res, "unknown"),
                "tempo": tempo, "iteracoes": None,
                "invariante": self.para_sfots(inv["do"]) if inv else None}


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Interpolantes e invariantes (`itp_mc`)

    Implementa o algoritmo da 1ª parte do Capítulo 4 (`cap4_1_mc_interpolantes.py`), com $R_n$ e $U_m$ sobre
    cópias $X_i$ e $Y_j$ das variáveis:

    1. $n=m=0$, $R_0\equiv\mathsf{I}$, $U_0\equiv\mathsf{E}$. Se $\mathsf{I}\land\mathsf{E}$ é `sat`: *unsafe*.
    2. Se $Q_{n,m}\equiv R_n\land(X_n=Y_m)\land U_m$ é `sat`: **unsafe**, com o par $(n,m)$.
    3. $C\leftarrow$ interpolante de $(A\equiv R_n\land(X_n=Y_m),\,U_m)$.
    4. Se $C(X_n)\land\mathsf{T}(X_n,X_{n+1})\land\neg C(X_{n+1})$ é `unsat`, $C$ é invariante: **safe**.
    5. **Rotina do majorante** ($S\leftarrow C$): $A\equiv S(X_n)\land\mathsf{T}(X_n,Y_m)$; se $A\land U_m$ é `sat`
       falha; $C^\ast\leftarrow$ interpolante de $(A,U_m)$; se $C^\ast\land\neg S$ é `unsat`, $S$ é invariante: **safe**;
       senão $S\leftarrow S\lor C^\ast$ e repete-se (com limite de iterações).
    6. Incrementa-se **um** dos índices (alternadamente) e volta-se a 2.

    **Interpolantes via CHCs.** A função `interpolate(A, B)` é a da ficha TP: $\mathit{Itp}$ é um
    predicado desconhecido sobre as variáveis comuns de $A$ e $B$, e o Spacer resolve as duas CHCs
    $A\to\mathit{Itp}$ e $\mathit{Itp}\land B\to\mathtt{False}$. Como o enunciado avisa, o interpolante pode vir
    com quantificadores; elimina-se com a tática `qe`/`qe2` (função `simplifica`). Como o domínio é finito
    ($\{0,1\}$) isso é sempre possível.
    """)


@app.function
def vars_livres(f): #do repositório
    #constantes inteiras (não interpretadas) que ocorrem em f 
    vistos, vs = set(), set()

    def fv(g):
        if g.get_id() in vistos:
            return
        vistos.add(g.get_id())
        if z3.is_app(g):
            if g.num_args() == 0 and g.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                vs.add(g)
            for c in g.children():
                fv(c)
        elif z3.is_quantifier(g):
            fv(g.body())

    fv(f)
    return vs


@app.function
def tem_quantificadores(f): #do repositório
    if z3.is_quantifier(f):
        return True
    return z3.is_app(f) and any(tem_quantificadores(c) for c in f.children())


@app.function
def simplifica(f, timeout=10_000): #do repositório
    """elimina quantificadores (qe2/qe) e simplifica no contexto"""
    if not tem_quantificadores(f):
        return z3.simplify(f)
    g = z3.Goal()
    g.add(f)
    t = z3.TryFor(z3.OrElse(z3.Then("qe2", "ctx-solver-simplify"),
                            z3.Then("qe", "ctx-solver-simplify"),
                            z3.Tactic("skip")), timeout)
    return z3.simplify(z3.Or([z3.And(*sg) for sg in t(g)]))


@app.function
def interpolate(A, B, timeout=20_000): #ficha tp e do repositório, acrescentei o caso sem vars comuns
    """interpolante de Craig de (A, B) com A ∧ B unsat, calculado com CHCs (Spacer)"""
    As, Bs = vars_livres(A), vars_livres(B)
    comuns = sorted(As & Bs, key=str)
    if not comuns:                       #sem símbolos comuns: o interpolante é False ou True
        return z3.BoolVal(False) if unsat(A) else z3.BoolVal(True)
    Itp = z3.Function("Itp", *([v.sort() for v in comuns] + [z3.BoolSort()]))
    C = Itp(*comuns)
    s = z3.SolverFor("HORN")
    s.set("timeout", timeout)
    s.add(z3.ForAll(list(As), z3.Implies(A, C)),
          z3.ForAll(list(Bs), z3.Implies(z3.And(C, B), z3.BoolVal(False))))
    r = s.check()
    if r != z3.sat:
        raise RuntimeError(f"o Spacer respondeu {r} ao calcular o interpolante")
    return simplifica(s.model().eval(C))


@app.class_definition
class Interpolantes:
    def __init__(self, S, max_iter=12, max_majorante=8):
        self.S, self.max_iter, self.max_majorante = S, max_iter, max_majorante
        self.registo = []

    def nota(self, n, m, passo, texto):
        self.registo.append((n, m, passo, texto))

    def itp(self, A, B, topo):
        """interpolante de (A, B) reescrito nas variáveis base S.x (a partir do estado `topo`)"""
        return self.S.subst(interpolate(A, B), topo, self.S.x)

    def resolve(self):
        S = self.S
        X = lambda i: S.estado(f"X{i}")
        Y = lambda j: S.estado(f"Y{j}")
        iguais = lambda s, t: z3.And([s[v] == t[v] for v in S.X])
        em = lambda f, st: S.subst(f, S.x, st)
        t0 = time.perf_counter()

        def fim(veredicto, dado, n, m):
            return {"resultado": veredicto, "dado": dado, "n": n, "m": m,
                    "tempo": time.perf_counter() - t0, "iteracoes": len({(a, b) for a, b, _, _ in self.registo}),
                    "invariante": dado if veredicto == "safe" else None, "registo": self.registo}

        if not unsat(S.I(S.x), S.E(S.x)):
            self.nota(0, 0, "1", "I ∧ E é sat")
            return fim("unsafe", (0, 0), 0, 0)
        n = m = 0
        Rn, Um = S.I(X(0)), S.E(Y(0))
        try:
            for it in range(self.max_iter):
                A = z3.And(Rn, iguais(X(n), Y(m)))
                if not unsat(A, Um):                                           #passo 2
                    self.nota(n, m, "2", f"Q_{n},{m} é sat: traço de {n + m} transições")
                    return fim("unsafe", (n, m), n, m)
                C = self.itp(A, Um, Y(m))                                      #passo 3
                self.nota(n, m, "3", f"C = {C}")
                if unsat(em(C, X(n)), S.T(X(n), X(n + 1)), z3.Not(em(C, X(n + 1)))):   #4
                    self.nota(n, m, "4", "C é invariante de T")
                    return fim("safe", C, n, m)
                self.nota(n, m, "4", "C não é invariante")
                Sx = C                                                         #5
                for k in range(self.max_majorante):
                    A5 = z3.And(em(Sx, X(n)), S.T(X(n), Y(m)))
                    if not unsat(A5, Um):
                        self.nota(n, m, f"5({k})", "S ∧ T ∧ U_m é sat: o majorante falha")
                        break
                    Cs = self.itp(A5, Um, Y(m))
                    if unsat(Cs, z3.Not(Sx)):
                        self.nota(n, m, f"5({k})", "C* → S: S é invariante")
                        return fim("safe", Sx, n, m)
                    Sx = z3.simplify(z3.Or(Sx, Cs))
                    self.nota(n, m, f"5({k})", "S ← S ∨ C*")
                else:
                    self.nota(n, m, "5", "limite de iterações do majorante")
                if it % 2 == 0:                                                #6
                    Rn = z3.And(Rn, S.T(X(n), X(n + 1)))
                    n += 1
                else:
                    Um = z3.And(Um, S.T(Y(m + 1), Y(m)))
                    m += 1
        except RuntimeError as e:
            self.nota(n, m, "erro", str(e))
        return fim("unknown", (n, m), n, m)


@app.function
def itp_mc(S, max_iter=12, max_majorante=8):
    """R3: ('safe', invariante) ou ('unsafe', (n, m)) (ou ('unknown', (n, m)) se esgotar os limites)"""
    r = Interpolantes(S, max_iter, max_majorante).resolve()
    return r["resultado"], (r["invariante"] if r["resultado"] == "safe" else (r["n"], r["m"]))


@app.cell
def _(Anel):
    def corre_todos(N, regenera, algoritmos=("PDR", "Interpolantes", "Spacer")):
        """corre os algoritmos pedidos e verifica de forma independente os invariantes.
        Devolve (S, {algoritmo: resultado}, resposta_da_referencia_BFS_ou_None)"""
        S = Anel(N, regenera)
        out = {}
        if "PDR" in algoritmos:
            out["PDR"] = ViaCFA(S).pdr()
        if "Interpolantes" in algoritmos:
            out["Interpolantes"] = Interpolantes(S).resolve()
        if "Spacer" in algoritmos:
            out["Spacer"] = ViaCFA(S).spacer()
        for r in out.values():
            inv = r.get("invariante")
            r["inv_ok"] = all(e_invariante(S, inv).values()) if inv is not None else None
            r["dimensao"] = dimensao(inv) if inv is not None else None
        ref = ("unsafe" if ReferenciaPython(N, regenera).tem_erro() else "safe") if N <= 3 else None
        return S, out, ref

    return (corre_todos,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Os três algoritmos para $N=2$

    Esta célula corre **PDR**, **interpolantes** (`itp_mc`) e **Spacer**, verifica cada invariante com
    `e_invariante` e compara com a pesquisa em largura. (Demora algumas dezenas de segundos, por causa do
    PDR didático.)

    Com recurso a LLM.
    """)


@app.cell
def _(corre_todos):
    res_N2 = {reg: corre_todos(2, reg) for reg in (False, True)}
    _linhas = []
    for _reg, (_S, _out, _ref) in res_N2.items():
        for _alg, _r in _out.items():
            assert _r["resultado"] == _ref, f"{_alg} discorda da BFS (regenera={_reg}): {_r['resultado']} vs {_ref}"
            if _r["resultado"] == "safe":
                assert _r["inv_ok"], f"o invariante de {_alg} não passou em e_invariante"
            _linhas.append(f"| {'sim' if _reg else 'não'} | {_alg} | {_r['resultado']} | {_r['tempo']:.2f} s | "
                           f"{_r['iteracoes'] if _r['iteracoes'] is not None else '—'} | "
                           f"{_r['dimensao'] if _r['dimensao'] is not None else '—'} | "
                           f"{'✅' if _r['inv_ok'] else ('—' if _r['inv_ok'] is None else '❌')} |")
    mo.md("| regenera | algoritmo | resultado | tempo | iterações | átomos do invariante | `e_invariante` |\n"
          "|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
          + "\n\n✅ Todos os algoritmos concordam entre si e com a pesquisa em largura, e todos os invariantes "
            "passam em `e_invariante`.\n\n_Iterações_: frames $N$ no PDR; pares $(n,m)$ distintos visitados nos "
            "interpolantes; o Spacer não as expõe.")
    return (res_N2,)


@app.cell(hide_code=True)
def _(res_N2):
    _S, _out, _ = res_N2[False]
    mo.md(f"""
    **Invariantes (versão segura, $N=2$).** O do Spacer é pequeno e diz o que o argumento informal diz:

    ```
    {" ".join(str(simplifica(_out['Spacer']['invariante'])).split())}
    ```

    ou seja, nunca há dois testemunhos, nem dois processos na secção crítica, nem um na secção crítica com o
    testemunho do outro. O do PDR tem {_out['PDR']['lemas']} lemas e o dos interpolantes
    {_out['Interpolantes']['dimensao']} átomos: são correctos (passam em `e_invariante`), mas bem menos legíveis.
    """)


@app.cell
def _(Anel):
    def test_e_invariante():
        for N in (2, 3):
            S = Anel(N)
            assert all(e_invariante(S, inv_a_mao(S)).values())            #o invariante informal é indutivo
            assert not all(e_invariante(S, z3.Not(S.E(S.x))).values())    #¬E não é indutivo
            assert not e_invariante(S, z3.Not(S.E(S.x)))["inv ∧ T ∧ ¬inv'"]
            assert not all(e_invariante(S, z3.BoolVal(True)).values())     #True não exclui E
            assert not all(e_invariante(S, z3.BoolVal(False)).values())

    return


@app.cell
def _(Anel):
    def test_spacer_concorda_com_bfs():
        for N in (2, 3):
            for reg in (False, True):
                S = Anel(N, reg)
                r = ViaCFA(S).spacer()
                esperado = "unsafe" if ReferenciaPython(N, reg).tem_erro() else "safe"
                assert r["resultado"] == esperado
                if esperado == "safe":
                    assert all(e_invariante(S, r["invariante"]).values())

    return


@app.cell
def _(Anel):
    def test_itp_mc_N2():
        for reg in (False, True):
            S = Anel(2, reg)
            veredicto, dado = itp_mc(S)
            R = ReferenciaPython(2, reg)
            if R.tem_erro():
                assert veredicto == "unsafe"
                assert sum(dado) == R.distancia_erro()               #(n, m) com n + m = comprimento mínimo
            else:
                assert veredicto == "safe"
                assert all(e_invariante(S, dado).values())

    return


@app.cell
def _(Anel):
    def test_pdr_N2():
        for reg in (False, True):
            S = Anel(2, reg)
            r = ViaCFA(S).pdr()
            R = ReferenciaPython(2, reg)
            if R.tem_erro():
                assert r["resultado"] == "unsafe"
                assert len(r["caminho"]) - 3 == R.distancia_erro()   #system → do → … → do → error
            else:
                assert r["resultado"] == "safe"
                assert all(e_invariante(S, r["invariante"]).values())

    return


@app.function
def test_pdr_usa_o_codigo_do_repositorio():
    """A tradução não reimplementa o PDR: usa a classe PDR do pdr_lia.py."""
    d = carrega_pdr()
    assert {"PDR", "CFA", "spacer", "e_modelo"} <= set(d)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 4 — a variante com regeneração e o traço de erro (BMC)

    Com a regra **regenerar** ($w_i\land\neg t_i\to t_i'=1$) um processo à espera sem testemunho cria um
    segundo, e o argumento do "um só testemunho" cai. O Spacer, o PDR e os interpolantes detetam-no (tabela acima).

    `bmc(S, K)` (R4) segue o `bmc` do `cap3_fots_bmc.py`: para $k=0,1,\dots,K$ pergunta se
    $\mathsf{I}(X_0)\land\bigwedge_{i<k}\mathsf{T}(X_i,X_{i+1})\land\mathsf{E}(X_k)$ é satisfazível. Como $k$
    cresce, o primeiro `sat` dá o **traço mais curto**. Em cada passo identifica-se, avaliando as fórmulas de
    `S.regras` no modelo, **qual a regra e qual o processo** que se moveram.
    """)


@app.class_definition
class BMC:
    def __init__(self, S):
        self.S = S

    def identifica(self, m, s, t):
        """(regra, processo) cuja fórmula é verdadeira no modelo m para a transição s → t"""
        for regra, i, f in self.S.regras(s, t):
            if z3.is_true(m.eval(f, model_completion=True)):
                return regra, i
        return None

    def traco(self, K):
        S = self.S
        for k in range(K + 1):
            X = [S.estado(f"b{i}") for i in range(k + 1)]
            s = z3.Solver()
            s.add(S.I(X[0]), *[S.T(X[i], X[i + 1]) for i in range(k)], S.E(X[k]))
            if s.check() == z3.sat:
                m = s.model()
                return {"comprimento": k,
                        "estados": [valores(S, m, x) for x in X],
                        "passos": [self.identifica(m, X[i], X[i + 1]) for i in range(k)]}
        return None


@app.function
def bmc(S, K):
    """R4: o traço mais curto de I a E com comprimento <= K, ou None
    Traço ={'comprimento', 'estados' [dicionários], 'passos' [(regra, processo)]}"""
    return BMC(S).traco(K)


@app.function
def e_traco(S, traco):
    """verifica se o traço é mesmo um traço do SFOTS. Começa em I, cada passo satisfaz T (e a regra indicada), acaba em E"""
    est = [{v: z3.IntVal(d[v]) for v in S.X} for d in traco["estados"]]
    verdade = lambda f: z3.is_true(z3.simplify(f))
    if not (verdade(S.I(est[0])) and verdade(S.E(est[-1]))):
        return False
    for i, (regra, p) in enumerate(traco["passos"]):
        if not verdade(S.T(est[i], est[i + 1])):
            return False
        if not any(verdade(f) for (r, q, f) in S.regras(est[i], est[i + 1]) if (r, q) == (regra, p)):
            return False
    return len(traco["estados"]) == len(traco["passos"]) + 1


@app.function
def mostra_traco(S, tr):
    """tabela markdown: passo, regra, processo e estado resultante (wct por processo)"""
    cab = ("| i | regra | processo | " + " | ".join(f"P{i}" for i in range(S.N)) + " |\n|---|---|---|"
           + "---|" * S.N + "\n")
    def est(d):
        return " | ".join(f"{d[f'w{p}']}{d[f'c{p}']}{d[f't{p}']}" for p in range(S.N))
    lin = [f"| 0 | (estado inicial) | | {est(tr['estados'][0])} |"]
    for i, (regra, p) in enumerate(tr["passos"]):
        lin.append(f"| {i + 1} | **{regra}** | {p} | {est(tr['estados'][i + 1])} |")
    return cab + "\n".join(lin)


@app.cell
def _():
    n_bmc_ui = mo.ui.slider(2, 5, value=3, label="N (processos)", show_value=True)
    n_bmc_ui
    return (n_bmc_ui,)


@app.cell
def _(Anel, n_bmc_ui):
    _N = n_bmc_ui.value
    _S, _Sreg = Anel(_N), Anel(_N, regenera=True)
    _seg = bmc(_S, 8)
    _tr = bmc(_Sreg, 8)
    assert _seg is None and _tr is not None and e_traco(_Sreg, _tr)
    mo.md(f"""
    **versão segura** ($N={_N}$): `bmc(S, 8)` = `{_seg}` — nenhum erro até 8 transições (a prova de segurança vem da alínea 3)

    **com regeneração** ($N={_N}$): traço de erro com **{_tr['comprimento']} transições** (o mais curto,
    `e_traco` confirma que é um traço do SFOTS). Cada estado é `wct` por processo

    {mostra_traco(_Sreg, _tr)}

    o processo que regenera cria um segundo testemunho, depois os dois entram na secção crítica
    """)


@app.cell
def _(Anel):
    def test_bmc_traco_mais_curto():
        for N in (2, 3, 4):
            #não há erro até K
            assert bmc(Anel(N), 8) is None
            #com regeneração: o comprimento coincide com a pesquisa em largura e o traço é válido
            S = Anel(N, True)
            tr = bmc(S, 8)
            assert tr is not None
            assert tr["comprimento"] == ReferenciaPython(N, True).distancia_erro()
            assert e_traco(S, tr)
            assert any(r == "regenerar" for r, _ in tr["passos"])

    return


@app.cell
def _(Anel):
    def test_bmc_respeita_o_limite():
        S = Anel(3, True)
        assert bmc(S, 4) is None                      #o traço mais curto tem 5 transições
        assert bmc(S, 5)["comprimento"] == 5

    return


@app.cell
def _(Anel):
    def test_e_traco_rejeita_tracos_falsos():
        S = Anel(2, True)
        tr = bmc(S, 8)
        mau = {**tr, "passos": [("pedir", 0)] + tr["passos"][1:]}          #regra errada num passo
        assert not e_traco(S, mau) or tr["passos"][0] == ("pedir", 0)
        mau2 = {**tr, "estados": tr["estados"][:-1], "passos": tr["passos"][:-1]}   #não acaba em E
        assert not e_traco(S, mau2)
        outro = Anel(2)                                                      #sem regenerar: o traço deixa de ser válido
        assert not e_traco(outro, tr)

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Alínea 5 — comparação para $N$ crescente

    Para cada $N$ e para a versão segura e a variante com regeneração, a tabela regista de cada algoritmo o
    resultado, o tempo, as iterações (frames do PDR; pares $(n,m)$ distintos nos interpolantes; o Spacer não
    as expõe), a dimensão do invariante (nº de predicados atómicos, e lemas no PDR) e se o invariante passa em
    `e_invariante`. A coluna **BFS** é a referência independente (só para $N\le3$).

    **Onde fica o limite.** Tempos medidos (máquina com 2 núcleos, os do $N=4$ do PDR e dos interpolantes
    foram medidos com quatro processos em paralelo, por isso são **majorantes**: sozinhos seriam bem menores,
    mas a ordem de grandeza mantém-se):

    | $N$ | PDR didático | interpolantes (`itp_mc`) | Spacer |
    |---|---|---|---|
    | 2 | 5–7 s | 0,6–0,8 s | ≈ 0,1 s |
    | 3 | 39–55 s | 5–10 s | 0,2–0,3 s |
    | 4 | ≈ 630–660 s (533 lemas na versão segura) | seguro: **`unknown`** (o Spacer não calcula um interpolante em 20 s); com regeneração: ≈ 107 s | 0,5–1 s |
    | 5 | — | — | ≈ 1 s |
    | 6 | — | — | 2–4 s |

    * O **PDR didático** cresce depressa mas **termina e dá a resposta certa** até $N=4$, é o `unknown` dos interpolantes em $N=4$ que mostra o limite deles, e não o do PDR.
    * Os **interpolantes** esgotam-se primeiro na versão segura: cada interpolante é uma chamada ao Spacer sobre
      fórmulas com $3N$ variáveis duplicadas, e a $S\leftarrow S\lor C^\ast$ do majorante acumula disjunções.
    * O **Spacer** aplicado diretamente às CHCs do CFA não tem limite prático aqui ($N=6$ em poucos segundos).

    Por isso a tabela interativa abaixo corre por omissão só $N=2$, o botão chega a $N=3$.
    """)


@app.cell
def _():
    n_max_ui = mo.ui.slider(2, 5, value=2, label="N máximo", show_value=True)
    com_pdr_ui = mo.ui.checkbox(value=True, label="incluir o PDR (lento a partir de N = 3)")
    com_itp_ui = mo.ui.checkbox(value=True, label="incluir interpolantes (lento a partir de N = 4)")
    correr_ui = mo.ui.run_button(label="Correr a comparação")
    mo.hstack([n_max_ui, com_pdr_ui, com_itp_ui, correr_ui], justify="start")
    return com_itp_ui, com_pdr_ui, correr_ui, n_max_ui


@app.cell
def _(com_itp_ui, com_pdr_ui, corre_todos, correr_ui, n_max_ui, res_N2):
    mo.stop(not correr_ui.value, mo.md("_Escolha o N máximo e carregue em **Correr a comparação** "
                                       "(para N = 2 os resultados já calculados acima são reutilizados)._"))
    _algs = (["PDR"] if com_pdr_ui.value else []) + (["Interpolantes"] if com_itp_ui.value else []) + ["Spacer"]
    _linhas, _concordam = [], True
    for _N in range(2, n_max_ui.value + 1):
        for _reg in (False, True):
            if _N == 2 and set(_algs) <= {"PDR", "Interpolantes", "Spacer"}:
                _S, _out, _ref = res_N2[_reg]
                _out = {a: r for a, r in _out.items() if a in _algs}
            else:
                _S, _out, _ref = corre_todos(_N, _reg, tuple(_algs))
            _veredictos = {r["resultado"] for r in _out.values() if r["resultado"] != "unknown"} \
                | ({_ref} if _ref else set())      #unknown = sem conclusão
            _concordam &= len(_veredictos) == 1
            for _alg, _r in _out.items():
                _linhas.append(
                    f"| {_N} | {'sim' if _reg else 'não'} | {_alg} | {_r['resultado']} | {_r['tempo']:.2f} s | "
                    f"{_r['iteracoes'] if _r['iteracoes'] is not None else '—'} | "
                    f"{_r['dimensao'] if _r['dimensao'] is not None else '—'}"
                    f"{' (' + str(_r['lemas']) + ' lemas)' if _alg == 'PDR' and _r.get('lemas') else ''} | "
                    f"{'✅' if _r['inv_ok'] else ('—' if _r['inv_ok'] is None else '❌')} | {_ref or '—'} |")
    mo.md("| N | regenera | algoritmo | resultado | tempo | iterações | invariante (átomos) | `e_invariante` | BFS |\n"
          "|---|---|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
          + f"\n\n**Os algoritmos {'concordam' if _concordam else 'nao concordam'} entre si (e com a BFS, quando existe); "
          "`unknown` = o algoritmo esgotou os limites sem concluir.**")


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    **Leitura da tabela.**

    * **Spacer** é de longe o mais rápido e o que dá os invariantes mais pequenos: generaliza com
      interpolação (lemas de Farkas) e descobre sozinho as quatro famílias de factos que o argumento
      informal usa ("não há dois testemunhos", "não há dois processos na secção crítica", ...).
    * **PDR didático** acaba por encontrar um invariante (só com MBP e retirada de literais), mas gasta muitas
      obrigações e produz centenas de lemas em $N=4$, o que lhe dá o tempo mais alto e o faz crescer depressa com $N$.
    * **Interpolantes**: o invariante vem do interpolante $C$ ou do majorante $S$, que são fórmulas
      grandes (dezenas a mais de uma centena de átomos) porque são projeções de $R_n$. O custo é dominado por `qe`
      e pelas chamadas ao Spacer, e em $N=4$ (versão segura) o algoritmo devolve `unknown`.
    * Na variante com regeneração **todos** concluem *unsafe*; o PDR dá o caminho no CFA e os interpolantes o par
      $(n,m)$ com $n+m=5$, o comprimento do traço mais curto (o que o `bmc` da alínea 4 confirma).
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Bónus do enunciado — invariante à mão e $k$-indução reforçada

    O invariante que traduz o argumento informal é $\mathsf{inv}\equiv(\sum_i t_i=1)\land\bigwedge_i(c_i\to t_i)$.
    Verifica-se que é indutivo com `e_invariante`. Reforçando a propriedade $P\equiv\neg\mathsf{E}$ com
    $\mathsf{inv}$, a **1-indução** já funciona (o que a $k$-indução simples não conseguia para $N=3$):
    """)


@app.cell
def _(Anel):
    _linhas = []
    for _N in (2, 3, 4, 5):
        _S = Anel(_N)
        _ei = e_invariante(_S, inv_a_mao(_S))
        _simples = k_inducao(_S, 1)
        _reforcada = k_inducao(_S, 1, reforco=lambda s, _S=_S: z3.substitute(
            inv_a_mao(_S), *[(_S.x[v], s[v]) for v in _S.X]))
        assert all(_ei.values()) and _reforcada["provado"]
        _linhas.append(f"| {_N} | {'✅' if all(_ei.values()) else '❌'} | "
                       f"{'✅' if _simples['provado'] else '❌'} | {'✅' if _reforcada['provado'] else '❌'} |")
    mo.md("| N | `inv` é indutivo | 1-indução de ¬E | 1-indução de ¬E ∧ inv |\n|---|---|---|---|\n"
          + "\n".join(_linhas))


@app.cell
def _(Anel):
    def test_inducao_reforcada():
        for N in (2, 3, 4):
            S = Anel(N)
            assert all(e_invariante(S, inv_a_mao(S)).values())
            refor = lambda s, S=S: z3.substitute(inv_a_mao(S), *[(S.x[v], s[v]) for v in S.X])
            assert k_inducao(S, 1, reforco=refor)["provado"]
            assert not k_inducao(S, 1)["provado"]

    return


@app.cell
def _(corre_todos):
    def test_concordancia_N2():
        """os três algoritmos concordam entre si e com a BFS (versão segura e com regeneração). Gerado por LLM."""
        for reg in (False, True):
            S, out, ref = corre_todos(2, reg)
            assert {r["resultado"] for r in out.values()} == {ref}
            for r in out.values():
                if r["resultado"] == "safe":
                    assert r["inv_ok"]

    return


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## Como correr os testes

    * Na linha de comandos: `pytest anel_testemunho.py` (precisa de `pytest`).
    * Neste notebook: as células com `assert` falham (ficam vermelhas) se algo estiver mal: a tabela do
      $N=2$ confirma o acordo entre algoritmos, a BFS e `e_invariante`, e a alínea 4 confirma o traço com `e_traco`.
    * O `pdr_lia.py` do [repositório LC](https://github.com/jmvalenca/LC.git) tem de estar na mesma pasta.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ##Uso de LLM
    Usei llm's para geração dos testes e ajuda com a generação do texto inicial, pois há imensas fórmulas matemáticas e não sabia como as colocar em formato marimo.

    Link do diálogo: https://chatgpt.com/share/6b15d868-5808-83eb-a1a3-fd5ff5563809

    ##Uso da ficha TP e do repositório do docente.
    Parte do código foi feito com ajuda da ficha da aula TP e do repositório de LC, como mencionado ao início e nos comentários dos códigos.
    """)


if __name__ == "__main__":
    app.run()
