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
    from z3 import (And, Or, Not, Implies, ForAll, BoolVal, BoolSort, Int, IntVal, IntSort, BitVec, BitVecVal, BitVecSort, ZeroExt, ULT, ULE, UGT, BVAddNoOverflow, Function, Solver, SolverFor, substitute, sat, unsat)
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
    Baseado nas notas da 3a parte, fazemos a verificação de overflow a priori, i.e. nos ramos `do -> error` e `do -> stop`. Desta forma atingimos `error` no passo anterior da soma resultar num overflow. Usamos `BvAddNoOverflow` para detectar overflow sem alargar as variáveis de estado.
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
        # assert w >= 2 and w % 2 == 0
        # assert 0 < B <= (1 << w)
        # assert tipo in ("BitVec", "Int")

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
        return BitVecVal(val, self.w) if self.tipo == "BitVec" else IntVal(val)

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
            return And(n_ == n, r_ == self._c(0), s_ == self._c(1), t_ == self._c(1))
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
                return BoolVal(True) if self.B == (1 << self.w) else ULT(n, self._c(self.B))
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
            return substitute(Q, (r, self._c(0)), (s, self._c(1)), (t, self._c(1)))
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


if __name__ == "__main__":
    app.run()
