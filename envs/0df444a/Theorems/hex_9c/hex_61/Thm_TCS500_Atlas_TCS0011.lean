-- Prove2me | Theorems.hex_9c.hex_61.Thm_TCS500_Atlas_TCS0011
-- name    : TCS500.Atlas.TCS0011
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:12.681688+00:00
-- url     : https://prove2.me/theorems/9c617c65-df74-515a-9107-406a459c90b7
-- title:
--   Existence of complete EFX allocations for additive valuations (TCS-0011)
-- statement:
--   For all integers $n\ge4$ and $m\ge0$, and every matrix $(v_{ig})_{i\in[n],g\in[m]}$ of nonnegative real values, does there exist a complete allocation $(A_1,\ldots,A_n)$ such that $\sum_{h\in A_i}v_{ih}\ge\sum_{h\in A_j\setminus\{g\}}v_{ih}$ for every $i,j\in[n]$ and every $g\in A_j$ satisfying $v_{ig}>0$?
--
--   For an integer $k\ge0$, write $[k]=\{1,\ldots,k\}$, with $[0]=\varnothing$. There are $n$ agents and $m$ indivisible goods. The finite nonnegative real number $v_{ig}$ is agent $i$'s value for good $g$; her value for a bundle $S\subseteq[m]$ is $v_i(S)=\sum_{g\in S}v_{ig}$. A complete allocation is an ordered partition $(A_1,\ldots,A_n)$ into pairwise disjoint subsets whose union is $[m]$; empty bundles are allowed and every good is allocated exactly once. Envy-freeness up to any positively valued good (EFX) means that, for all agents $i,j$ and all $g\in A_j$ with $v_{ig}>0$, one has $v_i(A_i)\ge v_i(A_j\setminus\{g\})$. Both the positivity test and the comparison use agent $i$'s valuation. If all goods in $A_j$ have value zero for $i$, there is no inequality for that pair. Values need not be rational or strictly positive. No payments, chores, discarded goods, randomized allocations, or efficiency requirement are present. This uses the positive-good convention of Definition 5 in the cited survey; the stronger per-allocation condition EFX-zero also tests goods with value zero.
--
--   Give a complete Lean-checked proof of existence for every valuation matrix in the stated domain, or prove its negation in Lean: there are finite $n\ge4$, $m\ge0$, and nonnegative additive valuations for which every complete partition violates at least one of the stated EFX inequalities. The target is existence, with no algorithmic, efficiency or stronger fairness requirement.
-- source:
--   TCS-0011, Existence of complete EFX allocations for additive valuations, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0011.  Problem 3: Does EFX always exist?, Problem 3 https://tcsopenproblems.com/problem/3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/EFX/Card.lean (TCS500.EFX.Statement). TCS500 card TCS-0011. https://vaclavrozhon.github.io/atlas/index.html#TCS-0011. EFX definition in Amanatidis et al., Fair Division of Indivisible Goods: A Survey, Definition 5. https://arxiv.org/abs/2202.07551.

import Definitions.hex_c8.hex_9f.Def_ParetoEFX296_Approx_Setting
open ParetoEFX296.Approx

theorem TCS500.Atlas.TCS0011 :
    ∀ (n m : Nat), 4 ≤ n → ∀ v : Fin n → Fin m → ℝ,
      (∀ i g, 0 ≤ v i g) → ∃ owner : Allocation (Fin n) (Fin m),
        ∀ i j, ∀ g ∈ bundle owner j, 0 < v i g →
          value v i ((bundle owner j).erase g) ≤ value v i (bundle owner i) := by sorry
