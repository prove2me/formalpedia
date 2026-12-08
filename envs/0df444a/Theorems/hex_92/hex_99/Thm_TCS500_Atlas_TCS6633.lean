-- Prove2me | Theorems.hex_92.hex_99.Thm_TCS500_Atlas_TCS6633
-- name    : TCS500.Atlas.TCS6633
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:24.34339+00:00
-- url     : https://prove2.me/theorems/9299c70f-8f85-5dc1-afa0-ceeadd613997
-- title:
--   Polynomial query complexity of exact envy-free cake cutting (TCS-6633)
-- statement:
--   Do there exist absolute integers $C,d\ge1$ and one uniform deterministic Robertson–Webb protocol which, for every integer $n\ge1$ and every profile of $n$ nonatomic additive cake valuations, makes at most $Cn^d$ queries and produces a partition $(A_1,\ldots,A_n)$ of the entire cake satisfying
--
--
--   $$
--
--    \mu_i(A_i)\ge\mu_i(A_j)\qquad\text{for every }1\le i,j\le n?
--
--   $$
--
--
--   Every allocated piece may be a finite union of intervals. The allocation must be complete and exactly envy-free on every profile and for every valid choice of cut-query responses.
--
--   The cake is $[0,1]$. Agent $i$'s valuation $\mu_i$ is an arbitrary nonatomic Borel probability measure: it is nonnegative and countably additive, $\mu_i([0,1])=1$, and $\mu_i(\{x\})=0$ for every point $x$. A piece is a finite union of intervals, with endpoints assigned consistently to make the pieces disjoint. Endpoints have zero value for every agent. Measures need not have densities, and there is no bound on density, number of breakpoints or description complexity. No distribution over profiles is assumed.
--
--   The protocol receives $n$ and accesses valuations only through these exact oracles:
--
--   $\operatorname{Eval}(i,x,y)$, for known marks $0\le x\le y\le1$, returns $\mu_i([x,y])$.
--
--   $\operatorname{Cut}(i,x,\alpha)$, for a known mark $x$ and a requested real value $0\le\alpha\le\mu_i([x,1])$, returns some $y\in[x,1]$ such that $\mu_i([x,y])=\alpha$. This returned coordinate becomes a known mark. Initially only $0$ and $1$ are known. Nonatomicity guarantees existence of an answer. If an interval has zero value, a cut may have several valid positions; every such response must preserve the guarantee. The protocol must issue only valid queries.
--
--   Each evaluation or cut call counts as one query. The protocol may combine interval values by additivity and use previously learned values without paying again. It may query one agent at a mark obtained from another. The final allocation must use endpoints among the known marks; arbitrary newly guessed endpoints are not available as free cuts.
--
--   Uniformity means one finite program for all $n$. Between queries it may use integer computation, store and copy exact real answers, perform real addition, subtraction, multiplication and division by a nonzero number, and compare real numbers exactly. Its program has rational real constants and may perform arbitrary finite loops and finite searches. Only the number of oracle calls is bounded; no time, memory or bit-precision bound is imposed on this local computation. It must nevertheless terminate after finitely many operations on every allowed execution. This specifies a query model with exact real arithmetic, not a Turing computation of the digits of arbitrary valuation reals.
--
--   The output lists, for each agent, finitely many intervals with known endpoints. Their union covers $[0,1]$, and no interior point belongs to two agents' pieces. Shared boundary points are assigned to one incident piece. Empty pieces are allowed, but no positive-length residue may be discarded, even if all agents value it at zero.
--
--   Envy-freeness compares all pieces using the evaluating agent's own measure. It requires every displayed inequality exactly, with no additive or multiplicative fairness error. It does not require a connected piece per agent or impose any incentive-compatibility condition. The query bound is worst-case over both valuation profiles and valid oracle responses. There is no randomization or favorable-profile exception.
--
--   Give a complete Lean-checked construction of one protocol and constants satisfying the statement, with proofs of query validity, termination, complete allocation, exact envy-freeness and the uniform polynomial query bound; or give a complete Lean-checked refutation of this existence claim in the specified model.
--
--   A protocol with an arbitrary finite bound depending on $n$, a polynomial average-case or approximate-fairness guarantee, or a protocol leaving cake unallocated is insufficient. A lower bound for one particular procedure does not rule out all polynomial-query protocols. This is an existence question about an exact fairness property and an asymptotic resource bound, so numerical approximation of envy does not meet the answer criterion.
-- source:
--   TCS-6633, Polynomial query complexity of exact envy-free cake cutting, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6633. Qilin Ye; Yannan Bai Cutting Down the Tower: Single-Exponential Envy-Free Cake Cutting, Submitted 4 September 2026; Theorem 1.1 p. 3, model §2 p. 5, §4.6 pp. 22–23, open questions §5 pp. 23–24, exact oracle implementation Appendix C pp. 28–29 https://arxiv.org/abs/2609.05191v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RealExtra.lean (TCS500.Full.D.RealExtra.robertsonWebb).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS6633 :
    TCS500.Full.D.RealExtra.robertsonWebb := by sorry
