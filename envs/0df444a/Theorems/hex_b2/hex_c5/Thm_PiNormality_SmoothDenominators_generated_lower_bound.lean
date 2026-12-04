-- Prove2me | Theorems.hex_b2.hex_c5.Thm_PiNormality_SmoothDenominators_generated_lower_bound
-- name    : PiNormality.SmoothDenominators.generated_lower_bound
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:38:00.689479+00:00
-- url     : https://prove2.me/theorems/b2c54de3-2f3b-59c9-9f87-01ef70f73f09
-- title:
--   Passing from powers to finitely generated denominators
-- statement:
--   Assume the power-denominator lower bound for $\pi$ in every integer base. For any finite family of generators at least two and any $v>1$, all sufficiently large generated denominators $q$ satisfy $|\pi-p/q|>q^{-v}$ for every integer $p$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchSmoothDenominators.lean#L79-L158

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
open PiNormality.SmoothDenominators

theorem PiNormality.SmoothDenominators.generated_lower_bound (powerBound : ∀ b ≥ 2, RestrictedComparison.PowerDenominatorLowerBound b)
    {S : Finset ℕ} (ha : ∀ i ∈ S, 2 ≤ i) {v : ℝ} (hv : 1 < v) :
    ∀ᶠ q : ℕ in atTop, Generated S q → ∀ p : ℤ, (q : ℝ) ^ (-v) < |Real.pi - (p : ℝ) / q| := by sorry
