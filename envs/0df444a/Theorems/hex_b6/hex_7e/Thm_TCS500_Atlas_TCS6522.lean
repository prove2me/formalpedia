-- Prove2me | Theorems.hex_b6.hex_7e.Thm_TCS500_Atlas_TCS6522
-- name    : TCS500.Atlas.TCS6522
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:03.899806+00:00
-- url     : https://prove2.me/theorems/b67ec552-b73c-5692-8543-66fbe1cc0008
-- title:
--   Graph isomorphism in BQP (TCS-6522)
-- statement:
--   Does the ordinary graph-isomorphism decision problem belong to $\mathrm{BQP}$, bounded-error quantum polynomial time? That is, do there exist one uniform quantum algorithm and integers $C,c\ge1$ such that, for every pair of finite simple graphs given by their complete binary adjacency matrices, the algorithm decides whether a vertex bijection preserves adjacency, with error at most $1/3$, using at most $C(n+2)^c$ total elementary operations, where $n$ is the larger vertex count? No distributional or structural promise is imposed on the graphs.
--
--   For an integer $r\ge0$, write $[r]=\{1,\ldots,r\}$, with $[0]=\varnothing$. A finite simple graph on $[r]$ is an undirected graph with no loops or parallel edges. Its adjacency matrix $A\in\{0,1\}^{r\times r}$ is symmetric with zero diagonal. Each input graph is encoded by its binary order with a self-delimiting length prefix, followed by all adjacency entries in row-major order; the two graph encodings are concatenated. A prefix can be encoded as $1^t0$ followed by a $t$-bit binary order, using $t\ge1$ and the usual minimal binary representation. Invalid encodings are rejected. Graphs of different orders are not isomorphic. If both have order $r$, an isomorphism is a bijection $\pi:[r]\to[r]$ such that
--
--   $$
--   A_{uv}=B_{\pi(u),\pi(v)}\qquad\text{for every }u,v\in[r].
--   $$
--
--    The two order-zero graphs are isomorphic. A yes-instance has at least one such bijection; a no-instance has none. The algorithm must accept every yes-instance with probability at least $2/3$ and every no-instance with probability at most $1/3$. Its probability is over its quantum measurement outcomes and any internal random bits, separately for each fixed input. It receives only the explicit classical input, with no witness, nonuniform advice, graph-orbit state, isomorphism oracle, promised rigidity, degree bound or typical-input assumption. Here GI denotes this ordinary permutation-based relation, not the distinct relation called quantum graph isomorphism in nonlocal-game theory. The running time is polynomial in the graph order and hence in the explicit input length; malformed encodings must be rejected in time polynomial in their actual length.
--
--   The allowed elementary gates are $H,T,\mathrm{CNOT}$, where
--
--   $$
--   H=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad T=\begin{pmatrix}1&0\\0&e^{i\pi/4}\end{pmatrix},\qquad \mathrm{CNOT}|a,b\rangle=|a,a\mathbin\oplus b\rangle.
--   $$
--
--    Here $a,b$ are bits and $\oplus$ is addition modulo two. A quantum register of $r$ qubits has computational basis $\{|z\rangle:z\in\{0,1\}^r\}$; its pure state is a unit vector $\sum_z\alpha_z|z\rangle$ with complex coefficients. Gates act by their specified unitary matrices on selected qubits and as identity elsewhere. A computational-basis measurement of a register has outcome probabilities given by the squared norms of its corresponding state components. All working qubits start at zero. Classical control is performed by one finite Turing program with no advice; each classical bit step, each elementary gate, and each measured or initialized qubit is charged. Fair random bits, if used, cost one step each. All executions halt within the displayed worst-case bound. This uniform circuit-and-control model charges total work, including input parsing, data preparation, classical postprocessing and output, rather than only circuit depth.
--
--   Provide a complete Lean-checked proof that the specified language lies in BQP, including uniformity, bounded error on every input and polynomial total work, or a complete Lean-checked proof that it does not lie in BQP. A classical polynomial-time algorithm is a valid affirmative solution because it can be implemented within the quantum model with polynomial overhead. A negative proof must exclude all uniform bounded-error polynomial-time quantum algorithms, rather than only coset-state, Fourier-sampling or photonic-sampling methods. A necessary invariant that distinguishes only some nonisomorphic graphs, an efficient fixed relaxation, or uncharged preparation of a helpful state does not establish membership. The output is a proof of the yes/no complexity statement, not an approximate isomorphism score.
-- source:
--   TCS-6522, Graph isomorphism in BQP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6522. Scott Aaronson Ten Semi-Grand Challenges for Quantum Computing Theory, Challenge 5, Beyond Shor and Grover; written July 2005; historical motivation only https://www.scottaaronson.com/writings/qchallenge.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs6522).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS6522 :
    Atlas500.B.tcs6522 := by sorry
