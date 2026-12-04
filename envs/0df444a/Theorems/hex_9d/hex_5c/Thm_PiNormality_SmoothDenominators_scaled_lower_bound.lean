-- Prove2me | Theorems.hex_9d.hex_5c.Thm_PiNormality_SmoothDenominators_scaled_lower_bound
-- name    : PiNormality.SmoothDenominators.scaled_lower_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:40:55.613784+00:00
-- url     : https://prove2.me/theorems/9d5cc513-2e53-59bc-91c5-8b3d19746052
-- title:
--   Power-denominator estimates with a fixed integral factor
-- statement:
--   Assume the power-denominator bounds for $\pi$ in every base. Fix integers $b\ge2,c\ge1$ and $v>1$. For all sufficiently large $n$, every integer $p$ satisfies $|\pi-p/(cb^n)|>b^{-vn}$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchSmoothDenominators.lean#L160-L202

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators

theorem PiNormality.SmoothDenominators.scaled_lower_bound (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {b c : ℕ} (hb : 2 ≤ b) (hc : 0 < c) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b:ℝ) ^ (-v * n) < |Real.pi - (p:ℝ)/((c:ℝ)*(b:ℝ)^n)| := by sorry
