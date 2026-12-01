-- Prove2me | Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
-- name    : BOLDSelect.Balance.sampleCount_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:17:11.750157+00:00
-- url     : https://prove2.me/theorems/ce6acf80-d4ef-5ec9-bea9-547436ba359b
-- title:
--   The sample sizes add up to the number of stages: $\sum_x N^n_x=n$
-- statement:
--   Let $x^0,x^1,\dots$ be an allocation sequence over the alternatives $\{1,\dots,M\}$ and let $N^n_x=\sum_{m=0}^{n-1}\mathbf 1\{x^m=x\}$ be the number of samples assigned to $x$ in the first $n$ stages. Then
--
--   $$\sum_{x=1}^{M}N^n_x=n\qquad\text{for every } n.$$
--
--   This identity is behind the pigeonhole steps of the analysis: at least one alternative is sampled infinitely often, and the empirical proportions $N^n_x/n$ sum to one (§2, p. 3370; §3, p. 3371, where it is noted that dividing (10) by $n$ does not change its solution).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (definition of N^n_x) and §3 p. 3371

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- `∑_x N^n_x = n`: every stage `m < n` samples exactly one alternative. -/
theorem sampleCount_sum {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) :
    ∑ x, sampleCount xs n x = n := by sorry

end BOLDSelect.Balance
