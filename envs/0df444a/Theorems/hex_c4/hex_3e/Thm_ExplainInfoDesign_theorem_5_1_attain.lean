-- Prove2me | Theorems.hex_c4.hex_3e.Thm_ExplainInfoDesign_theorem_5_1_attain
-- name    : ExplainInfoDesign.theorem_5_1_attain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:41.830295+00:00
-- url     : https://prove2.me/theorems/c43ec1bc-ff0a-5cac-85d0-34f2449e7ce4
-- title:
--   Partition YES iff an $(n+1)$-partitional policy attains utility $1$
-- statement:
--   Let $c=(c_1,\dots,c_n)$ be a list of positive integers, $X=X(c)$ the set of the reduction of Section 5.1, $F=\mathrm{Uniform}[0,1]$, and $u$ either $1_X$ or the $L$-Lipschitz tent utility of footnote 9 ($L>0$). Then $c$ is a YES instance of Partition if and only if some $(n+1)$-interval-partitional policy has expected utility exactly $1$.
--
--   This is the form of the correctness of the reduction needed for the Karp reduction: the produced instance $(X,n+1)$ is a YES instance of the decision problem exactly when $c$ is.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Appendix B.1 (pp. 29-31)

import Mathlib
import Definitions.hex_14.hex_a4.Def_ExplainInfoDesign_Partition
import Definitions.hex_c1.hex_33.Def_ExplainInfoDesign_TentUtility
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_5_1_attain (c : List ℕ) (hc : ∀ a ∈ c, 0 < a) :
    (IsPartitionYes c ↔ ∃ π : Scheme ℝ (c.length + 1), IsIntervalPartitional (c.length + 1) π ∧
        expUtil unifUnit (binUtil (reductionSet c)) π = 1) ∧
      ∀ L : ℝ, 0 < L →
        (IsPartitionYes c ↔ ∃ π : Scheme ℝ (c.length + 1), IsIntervalPartitional (c.length + 1) π ∧
          expUtil unifUnit (tentUtil L (reductionSet c)) π = 1) := by sorry

end ExplainInfoDesign
