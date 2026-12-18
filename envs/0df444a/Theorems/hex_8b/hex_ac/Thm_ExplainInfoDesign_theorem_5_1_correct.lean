-- Prove2me | Theorems.hex_8b.hex_ac.Thm_ExplainInfoDesign_theorem_5_1_correct
-- name    : ExplainInfoDesign.theorem_5_1_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:26.489997+00:00
-- url     : https://prove2.me/theorems/8bac1bbb-0b84-52ec-a332-c34a8810b047
-- title:
--   Correctness of the Partition reduction
-- statement:
--   Let $c=(c_1,\dots,c_n)$ be a list of positive integers, $X=X(c)$ the set of the reduction of Section 5.1 (with $d=2^{-(n+1)}$ and $T=1+\sum_ic_i$, $X=\{d\}\cup\{d(3\cdot2^{j-1}\pm c_j/(2T)):j\in[n]\}$), $F=\mathrm{Uniform}[0,1]$, and $u$ either the indicator $1_X$ or the $L$-Lipschitz tent utility $u(x)=\max(0,\max_{q\in X}(1-L|x-q|))$ for some $L>0$. Then the following are equivalent:
--
--   1. $c$ is a YES instance of Partition (some $b\in\{\pm1\}^n$ has $\sum_ib_ic_i=0$);
--   2. $\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(n+1)=1$;
--   3. some interval-partitional policy, with any number of intervals, has expected utility $1$.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 5.1, Section 5.1 (pp. 23-24), Appendix B.1 (pp. 29-31) and footnote 9

import Mathlib
import Definitions.hex_14.hex_a4.Def_ExplainInfoDesign_Partition
import Definitions.hex_c1.hex_33.Def_ExplainInfoDesign_TentUtility
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_5_1_correct (c : List ℕ) (hc : ∀ a ∈ c, 0 < a) :
    ((IsPartitionYes c ↔ OPTpart unifUnit (binUtil (reductionSet c)) (c.length + 1) = 1) ∧
       (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (binUtil (reductionSet c)) π = 1)) ∧
      ∀ L : ℝ, 0 < L →
        (IsPartitionYes c ↔ OPTpart unifUnit (tentUtil L (reductionSet c)) (c.length + 1) = 1) ∧
        (IsPartitionYes c ↔ ∃ (K : ℕ) (π : Scheme ℝ K), IsIntervalPartitional K π ∧
          expUtil unifUnit (tentUtil L (reductionSet c)) π = 1) := by sorry

end ExplainInfoDesign
