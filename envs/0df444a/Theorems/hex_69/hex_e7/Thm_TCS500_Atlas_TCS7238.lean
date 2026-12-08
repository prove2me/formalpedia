-- Prove2me | Theorems.hex_69.hex_e7.Thm_TCS500_Atlas_TCS7238
-- name    : TCS500.Atlas.TCS7238
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:28.489494+00:00
-- url     : https://prove2.me/theorems/69e78860-a16a-5c83-a431-f7bb9d8706cf
-- title:
--   Polynomial-time refutation of random 3-SAT at constant density (TCS-7238)
-- statement:
--   Do there exist an integer $C\geq6$ and a uniform randomized polynomial-time algorithm $A$ such that $A$ never outputs $\mathrm{UNSAT}$ on any satisfiable $3$-CNF formula, and
--
--
--   $$
--
--   \lim_{n\to\infty}\Pr_{F\sim R_3(n,Cn),\,\rho}
--    [A(F;\rho)=\mathrm{UNSAT}]=1?
--
--   $$
--
--
--   The distribution $R_3$, exact soundness, and worst-case time bound are defined below. The constant $C$, machine and its time polynomial must be fixed before $n$; the probability includes the algorithm’s independent random bits $\rho$.
--
--   A Boolean variable takes values in $\{0,1\}$. A literal is a variable or its negation, a clause is a disjunction of literals, and a CNF formula is a conjunction of clauses. General inputs are explicitly listed $3$-CNF formulas, with at most three literals in each clause; repeated clauses, repeated literals and empty clauses are allowed. The empty clause is false. The number $n$ of named variables and the list length are encoded in binary, followed by binary indices and sign bits with delimiters. Valid indices lie in $[n]=\{1,\ldots,n\}$; unused variables are allowed. Let $N$ be the complete encoded length. Malformed encodings receive $\mathrm{UNKNOWN}$ in polynomial time.
--
--   For $n\geq3$, the random distribution $R_3(n,m)$ is an ordered list of $m$ independent clauses sampled with replacement. For each clause choose a uniformly random three-element subset of $[n]$, and independently negate each selected variable with probability $1/2$. Write its three variables in index order. Thus each random clause has three distinct variables, duplicate clauses may occur, and signs in all clauses are independent. This fixed-size distribution is not a planted distribution or a distribution conditioned on unsatisfiability.
--
--   The algorithm always outputs either $\mathrm{UNSAT}$ or $\mathrm{UNKNOWN}$. Exact soundness means that for every satisfiable input formula $F$ and every sequence $\rho$ of its random bits, $A(F;\rho)=\mathrm{UNKNOWN}$. On an unsatisfiable formula it may also return $\mathrm{UNKNOWN}$; the required frequency of success applies only to the stated random distribution. Even on exceptional input formulas or random choices there is no allowed false assertion of unsatisfiability.
--
--   Use a uniform randomized multitape Turing machine with independent fair bits and no advice or external oracle. There must be integers $K,d\geq1$ such that every computation takes at most $K(N+1)^d$ bit operations on every input and every random-bit sequence, including adversarial formulas. Reading random bits and producing the answer are charged, so only polynomially many bits may be used. This is a worst-case bound, not an expected-time bound on random formulas. Deterministic machines are included.
--
--   The probability limit requires that for every real $\eta>0$ there is an integer $n_0$ such that for every integer $n\geq\max\{3,n_0\}$, the probability of $\mathrm{UNSAT}$ is at least $1-\eta$. The rate of convergence need not be supplied as an algorithm. The density $C$ is an absolute constant, not a function tending to infinity with $n$. Choosing integer $C\geq6$ loses no successful smaller constant-density regime: on a denser input the algorithm can run a lower-density refuter on the appropriate clause prefix, whose distribution is exactly the lower-density model. Unsatisfiability of a prefix implies unsatisfiability of the full formula, preserving soundness.
--
--   No named proof system or explicit derivation format is imposed. The output $\mathrm{UNSAT}$ must be justified by the proven soundness of the algorithm; the machine need not print a resolution or sum-of-squares proof. Existence of short unsatisfiability certificates without an efficient way of finding them does not meet this definition.
--
--   Give a complete mathematically correct proof checked in Lean of the stated existence proposition or its logical negation. A positive answer must supply one constant $C$, one uniform algorithm, its worst-case polynomial time bound, exact soundness for every satisfiable input and every random-bit sequence, and the success limit for $R_3(n,Cn)$.
--
--   A negative answer must rule out every such constant and every such algorithm. Equivalently, for every proposed sound polynomial-time $A$ and every integer $C\geq6$, there must be some $\eta>0$ such that failure probability is at least $\eta$ for arbitrarily large $n$. Showing failure for a single algorithm, proof system or finite set of inputs is insufficient. A conditional theorem under an unproved complexity assumption is partial progress on this unconditional target. Algorithms requiring a growing clause density, allowing erroneous refutations on rare satisfiable inputs, or merely distinguishing a planted distribution do not satisfy the criterion.
-- source:
--   TCS-7238, Polynomial-time refutation of random 3-SAT at constant density, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7238. Sarah R. Allen; Ryan O’Donnell; David Witmer How to refute a random CSP, Introduction §1, pp. 1–2, and Definition 3.7: exact-sound refutation, gap refutation, planted detection and the distinction between efficient search and existence of refutations. https://www.cs.cmu.edu/~odonnell/papers/random-csp-refutation.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Average.lean (Atlas500.GroupC.TCS7238).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS7238 :
    Atlas500.GroupC.TCS7238 := by sorry
