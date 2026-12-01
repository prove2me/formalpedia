-- Prove2me | Theorems.hex_92.hex_11.Thm_BOLDSelect_Balance_bold_balance_crosses_one_of_consistent
-- name    : BOLDSelect.Balance.bold_balance_crosses_one_of_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:51:14.848483+00:00
-- url     : https://prove2.me/theorems/9211721e-de36-58f0-87ab-2524356eb672
-- title:
--   Along a consistent run, condition (12) holds and fails infinitely often
-- statement:
--   Let $x^*$ be the alternative with the strictly largest true mean. Suppose the observations of each alternative satisfy the strong law $\frac1k\sum_{j<k}W^{j}_x\to\mu_x$ along the given path, and let $x^0,x^1,\dots$ be a run of BOLD that is consistent, i.e. $N^n_x\to\infty$ for every $x$. Write $\Delta^n=\sum_{x\ne x^*}I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})/I_x(u^n_{x^*,x};\theta^n_x)$ for the left side of (12). Then:
--
--   1. there are infinitely many stages $n$ at which $x^n=x^*$ and $\Delta^n>1$; and
--   2. there are infinitely many stages $n$ at which $x^n\ne x^*$ and $\Delta^n\le1$.
--
--   That is, condition (12) both succeeds and fails infinitely many times, so $\Delta^n$ crosses the level $1$ infinitely often from both sides. This is the starting point of the paper's discussion of Theorem 3.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, discussion of the proof of Theorem 3 ("condition (12) both succeeds and fails infinitely many times")

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_balance_crosses_one_of_consistent
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (w : Fin M → ℕ → ℝ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    (∃ᶠ n in atTop, xs n = xstar ∧
        1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) ∧
      ∃ᶠ n in atTop, xs n ≠ xstar ∧
        ¬ 1 < balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar := by sorry

end BOLDSelect.Balance
