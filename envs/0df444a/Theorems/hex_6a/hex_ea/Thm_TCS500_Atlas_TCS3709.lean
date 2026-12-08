-- Prove2me | Theorems.hex_6a.hex_ea.Thm_TCS500_Atlas_TCS3709
-- name    : TCS500.Atlas.TCS3709
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:30.763324+00:00
-- url     : https://prove2.me/theorems/6aeac06e-a61e-5567-9851-230b760a4169
-- title:
--   Quantum query-to-communication lifting (TCS-3709)
-- statement:
--   Do there exist constants $C\ge1$ and an integer $k\ge0$ such that, for every $n\ge2$, there is a total nonconstant Boolean communication gadget $g_n:\{0,1\}^{a_n}\times\{0,1\}^{b_n}\to\{0,1\}$, with finite positive integers $a_n,b_n$, for which every partial Boolean function $f:D\to\{0,1\}$, $D\subseteq\{0,1\}^n$, satisfies
--
--   $$
--   \frac{Q_{1/3}(f)}{C(\log_2n)^k}\ \le\ Q^*_{1/3}(f\circ g_n^n)\ \le\ C(\log_2n)^k Q_{1/3}(f)?
--   $$
--
--    Here $Q_{1/3}$ is quantum query complexity and $Q^*_{1/3}$ is two-party quantum communication complexity with unrestricted prior entanglement. Both have worst-case error at most $1/3$. The gadget depends on $n$, but not on $D$ or $f$, and the constants are common to the entire family.
--
--   For $z\in D\subseteq\{0,1\}^n$, a query applies $O_z:|i,b,w\rangle\mapsto|i,b\mathbin{\oplus}z_i,w\rangle$, where $i\in[n]$, $b\in\{0,1\}$, and $w$ denotes an arbitrary finite workspace. A quantum query algorithm starts in an input-independent state, uses arbitrary input-independent local quantum operations and measurements between queries, and produces $f(z)$ with probability at least $2/3$ on every promised $z$. $Q_{1/3}(f)$ is the minimum worst-case number of calls to $O_z$, counting all branches. Computation between queries is free; there is no uniformity or finite-gate-set restriction. A function constant on its promise, including an empty promise, has query complexity zero. For the composed communication problem Alice receives $x=(x_1,\ldots,x_n)$ with $x_i\in\{0,1\}^{a_n}$, Bob receives $y=(y_1,\ldots,y_n)$ with $y_i\in\{0,1\}^{b_n}$, and the promise is that $z=(g_n(x_i,y_i))_{i=1}^n$ belongs to $D$. Bob must output $f(z)$. A protocol has arbitrary finite-dimensional local registers and any finite-dimensional shared initial state independent of the inputs, with no bound on its entanglement. It may exchange messages in both directions, perform arbitrary local quantum operations and measurements depending on its own input and local history, and use shared or private randomness. All communicated qubits in both directions count; a classical bit sent as a message costs one qubit. Local computation, local memory, and the shared initial state are free. $Q^*_{1/3}$ is the minimum worst-case total communication over protocols whose error probability is at most $1/3$ for every promised input pair. The number of rounds is unrestricted, subject to finite protocol length; communication cost includes every branch. Query algorithms and protocols may depend on the particular finite function and promise and need not be uniformly constructible. The gadget family is existential: no efficient method to print its truth table, input-length bound on $a_n,b_n$, or fixed gadget independent of $n$ is required. Its communication cost is nevertheless constrained by the universal two-sided inequality, which includes coordinate functions $f(z)=z_i$. All logarithms in the inequality are base two.
--
--   Give a complete mathematically correct Lean proof of the existence of this gadget family and common constants with both inequalities for all $n,D,f$, or a complete Lean proof that no such family and constants exist. A theorem for a restricted class of outer functions, a fixed round bound, approximate polynomial degree instead of quantum query complexity, or a polynomial rather than polylogarithmic loss does not meet the stated affirmative target. The target is bounded-error lifting; a separate zero-error theorem is not also required.
-- source:
--   TCS-3709, Quantum query-to-communication lifting, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-3709. Shalev Ben-David; Robin Kothari Quantum Distinguishing Complexity, Zero-Error Algorithms, and Statistical Zero Knowledge, Section 2 query conventions; Section 7.1 and Theorem 18 on printed page 2:16, with partial-function scope in the proof https://doi.org/10.4230/LIPIcs.TQC.2019.2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedComplexity.lean (Atlas500.B.Extended.lifting).

import Definitions.hex_2e.hex_4f.Def_TCS500_B_Complexity

theorem TCS500.Atlas.TCS3709 :
    Atlas500.B.Extended.lifting := by sorry
