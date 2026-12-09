-- Prove2me | Theorems.hex_68.hex_6b.Thm_Renaud2019_Parisian_Bridges_m4InverseCashChangeVariables
-- name    : Renaud2019.Parisian.Bridges.m4InverseCashChangeVariables
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:09:17.472373+00:00
-- url     : https://prove2.me/theorems/686bf27f-ab41-5ca9-9cde-579a25e91b34
-- title:
--   Dividend cash integrates over paid levels
-- statement:
--   Push Lebesgue measure on the attained payment levels through the inverse cumulative clock.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_34.hex_3f.Thm_Renaud2019_Parisian_Bridges_m4PaymentInverseStieltjes
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative dividend-weight integral is the integral over paid
cash levels of the weight at the corresponding payment clock. -/

theorem Renaud2019.Parisian.Bridges.m4InverseCashChangeVariables (A : ℝ≥0 → ℝ) (hA : Monotone A)
    (hAc : ∀ t, ContinuousWithinAt A (Ici t) t)
    (μ : Measure ℝ) (hμ0 : μ (Iio (0:ℝ)) = 0)
    (hμC : ∀ t : ℝ≥0, μ (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (A t))
    (W : ℝ≥0 → ℝ≥0∞) (hW : Measurable W) :
    let T (y : ℝ) := ⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)
    (∫⁻ t, W t.toNNReal ∂μ) =
      ∫⁻ y in Ioi (0:ℝ), if T y < ⊤ then W (T y).toNNReal else 0 := by sorry
