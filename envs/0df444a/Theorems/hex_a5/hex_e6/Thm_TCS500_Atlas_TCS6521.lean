-- Prove2me | Theorems.hex_a5.hex_e6.Thm_TCS500_Atlas_TCS6521
-- name    : TCS500.Atlas.TCS6521
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:25.643462+00:00
-- url     : https://prove2.me/theorems/a5e6bf24-fe3a-5e14-8a4c-07bb64322b65
-- title:
--   Dihedral hidden subgroup problem in BQP (TCS-6521)
-- statement:
--   Does there exist one uniform quantum algorithm and integers $C,c\ge1$ such that, for every integer $N\ge2$, every integer $\ell\ge1$, every subgroup $H\le D_N$, and every function $f:D_N\to\{0,1\}^{\ell}$ hiding $H$ as defined below, the algorithm outputs a finite list generating exactly $H$ with probability at least $2/3$, using at most $C(\lceil\log_2N\rceil+\ell+2)^c$ total operations? The only external quantum oracle is the reversible evaluation of $f$. The bound is uniform over subgroup and hiding-function choices and includes both oracle calls and all other computation.
--
--   Let $\mathbb Z_N=\{0,1,\ldots,N-1\}$ with addition modulo $N$. The dihedral group $D_N=\mathbb Z_N\times\{0,1\}$ has multiplication
--
--   $$
--   (x,b)(y,d)=\bigl((x+(-1)^by)\bmod N,\ (b+d)\bmod2\bigr).
--   $$
--
--    Its identity is $(0,0)$. A subgroup is a subset containing the identity and closed under products and inverses. For $g\in D_N$, the left coset $gH$ is $\{gh:h\in H\}$. The hiding promise is
--
--   $$
--   f(g)=f(g')\quad\Longleftrightarrow\quad gH=g'H.
--   $$
--
--    Thus each coset has one label and distinct cosets have different labels; no structure in the label bits is promised. The classical input is $N$ in binary and the register width $\ell$ in unary, fixing input size at the parameter scale $\log N+\ell$ used in the inherited bound. With $m=\lceil\log_2N\rceil$, an element is encoded by $m$ bits for $x$, followed by one bit for $b$. Bit strings with $x\ge N$ are invalid element encodings. The oracle acts on a group register and an $\ell$-bit register by
--
--   $$
--   U_f|g,z\rangle=|g,z\mathbin\oplus f(g)\rangle
--   $$
--
--    for valid $g$, extended linearly to superpositions, and acts as identity on invalid group encodings. Here the XOR acts coordinatewise. Each invocation costs one operation; it is self-inverse. The algorithm has no classical truth table of $f$, subgroup description, coset-state preparation oracle, subset-sum oracle or uncharged random-access-memory service. It may implement additional operations using the allowed gates and controller, with their full cost charged. Output is a classical finite list of valid encoded elements; success means that the smallest subgroup containing all listed elements is $H$. The empty list generates the identity subgroup. Writing the list is charged, so its length is automatically bounded by the running time. The algorithm may fail with probability at most $1/3$, but its running-time guarantee holds on every execution. Probability is over its measurements and internal randomness for each fixed legal $N,\ell,H,f$. When $\ell$ is polynomial in $\log N$, as in the usual succinct oracle setting, the requested time is polynomial in $\log N$.
--
--   The allowed elementary gates are $H,T,\mathrm{CNOT}$, where
--
--   $$
--   H=\tfrac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad T=\begin{pmatrix}1&0\\0&e^{i\pi/4}\end{pmatrix},\qquad \mathrm{CNOT}|a,b\rangle=|a,a\mathbin\oplus b\rangle.
--   $$
--
--    Here $a,b$ are bits and $\oplus$ is addition modulo two. A quantum register of $r$ qubits has computational basis $\{|z\rangle:z\in\{0,1\}^r\}$; its pure state is a unit vector $\sum_z\alpha_z|z\rangle$ with complex coefficients. Gates act by their specified unitary matrices on selected qubits and as identity elsewhere. A computational-basis measurement of a register has outcome probabilities given by the squared norms of its corresponding state components. All working qubits start at zero. Classical control is performed by one finite Turing program with no advice; each classical bit step, each elementary gate, and each measured or initialized qubit is charged. Fair random bits, if used, cost one step each. All executions halt within the displayed worst-case bound. This uniform circuit-and-control model charges total work, including input parsing, data preparation, classical postprocessing and output, rather than only circuit depth.
--
--   Give a complete Lean-checked proof of existence of an algorithm with all stated guarantees, or of the logical negation ruling out every eligible uniform algorithm and polynomial total-work bound. An affirmative proof must establish exact subgroup-generation correctness with the specified probability for every legal hiding function. A negative proof must apply to the full model, not merely a particular sieve, measurement family or recently proposed procedure. Polynomial query complexity with superpolynomial postprocessing, a method requiring an additional oracle, or uncounted parallel work is insufficient. The target is a yes/no algorithm-existence statement; subgroup generators on each input must be exact, and numerical approximation of a group element is not an alternative answer.
-- source:
--   TCS-6521, Dihedral hidden subgroup problem in BQP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6521. Greg Kuperberg Another subexponential-time quantum algorithm for the dihedral hidden subgroup problem, Preprint posted 14 December 2011; TQC 2013, LIPIcs 22, 20–34. Checked full manuscript Sections 2–4, especially Proposition 4.2 and Corollary 4.3, distinguishing quantum-addressable memory from implementation without it. https://arxiv.org/abs/1112.3333. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Query.lean (Atlas500.B.tcs6521).

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

theorem TCS500.Atlas.TCS6521 :
    Atlas500.B.tcs6521 := by sorry
