-- Prove2me | Theorems.hex_a5.hex_32.Thm_Noba2021_Bridges_negativeJumpMeasureDominatesDrop
-- name    : Noba2021.Bridges.negativeJumpMeasureDominatesDrop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:18.710895+00:00
-- url     : https://prove2.me/theorems/a532bcdf-90b3-526a-a96a-6fdfcf03b765
-- title:
--   With nonnegative BV drift, decreases are bounded by the atomic negative jump measure
-- statement:
--   The signed finite-variation series on each interval is bounded below by the negative jump part, which is a finite measure carried by a countable set.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.negativeJumpMeasureDominatesDrop (X g : ℝ≥0 → ℝ) (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hg : Summable (fun z : Ioc (0:ℝ≥0) T => |g z|))
    (hX : ∀ t ≤ T, X t=b*(t:ℝ)+∑' z : Ioc (0:ℝ≥0) t,g z) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ S : Set ℝ, S.Countable ∧ μ Sᶜ=0) ∧
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → X s-X t ≤ (μ (Ioc (s:ℝ) (t:ℝ))).toReal := by sorry
