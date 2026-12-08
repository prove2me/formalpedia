-- Prove2me | Theorems.hex_a2.hex_ce.Thm_TCS500_Atlas_TCS0491
-- name    : TCS500.Atlas.TCS0491
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:29.650852+00:00
-- url     : https://prove2.me/theorems/a2ce852b-a1ae-5a87-8789-34a8e768d37c
-- title:
--   Log-squared query complexity of fixed-dimensional Tarski fixed points (TCS-0491)
-- statement:
--   For integers $n\ge2$ and $k\ge1$, let $Q(n,k)$ be the minimum worst-case number of deterministic adaptive value queries needed to find a fixed point of an unknown monotone function $f:[n]^k\to[n]^k$, where $[n]=\{1,\ldots,n\}$. Is
--
--   $$
--   \forall k\ge1\ \exists C_k>0\ \forall n\ge2:\quad Q(n,k)\le C_k(1+\log_2 n)^2?
--   $$
--
--    A query at $x\in[n]^k$ reveals the entire vector $f(x)$ at cost one. Arbitrary finite computation between queries is allowed. The constant $C_k$ may depend on $k$ but not on $n$ or $f$; no polynomial bound on its dependence on $k$ is required.
--
--   The grid $[n]^k$ consists of all integer vectors with $k$ coordinates in $[n]$. Its order is coordinatewise: $x\le y$ means $x_i\le y_i$ for every $i\in\{1,\ldots,k\}$. The oracle promise is that $x\le y$ implies $f(x)\le f(y)$. A fixed point is a vector $x$ with exact equality $f(x)=x$; any fixed point is an acceptable output, with no least or greatest requirement. For given $n,k$, a deterministic oracle decision tree is finite. Each internal node names a query vector and has branches indexed by possible returned vectors; the next query depends only on $n,k$ and the preceding transcript. Each leaf outputs a vector that is a fixed point for every promised oracle consistent with that leaf. Paths inconsistent with every promised oracle impose no correctness requirement. The tree’s cost is the maximum number of internal nodes on the path followed by any promised oracle. $Q(n,k)$ is the minimum such cost over all correct trees, with a separate tree allowed for each pair $n,k$. Thus no uniform or efficient construction of the optimal trees is built into the target. The only access to the unknown function is through the counted queries; no table, circuit, auxiliary advice about $f$, randomness or quantum query is provided. Reading or manipulating a returned vector and other finite internal computation do not add query cost. Monotonicity on this finite complete lattice guarantees existence of a fixed point. Every logarithm in the bound has base two.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed bound or its negation. A positive answer must establish correct decision trees with the stated worst-case query bound for every fixed dimension and every side length. A negative answer must show that there exists one fixed $k$ such that, for every $M>0$, some $n\ge2$ satisfies $Q(n,k)>M(1+\log_2 n)^2$. A logarithmic exponent that increases with $k$, or a lower bound whose contradiction requires $k$ to increase with $n$, does not settle the assertion. The target places no bound on internal computation time; a query-efficient result need not yield a polynomial-time algorithm for succinctly encoded functions.
-- source:
--   TCS-0491, Log-squared query complexity of fixed-dimensional Tarski fixed points, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0491. Kousha Etessami Can the current bounds for computing a Tarski fixed point on a finite (grid) lattice be improved?, Finite and Algorithmic Model Theory, Dagstuhl Seminar 22051 report; Section 4.2, printed pages 116–117 https://doi.org/10.4230/DagRep.12.1.101. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Combinatorics.lean (Atlas500.B.tcs0491).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS0491 :
    Atlas500.B.tcs0491 := by sorry
