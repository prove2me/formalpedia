-- Prove2me | Theorems.hex_d7.hex_b2.Thm_Noba2018_Periodic_Bridges_causalConvolutionFirstDerivative
-- name    : Noba2018.Periodic.Bridges.causalConvolutionFirstDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:47:07.422483+00:00
-- url     : https://prove2.me/theorems/d7b22d56-eedf-5b5f-a7d8-01451810bbf3
-- title:
--   First derivative of a zero-extended causal convolution
-- statement:
--   Fix a finite integration window, use the primitive Lipschitz bound, and discard the single Lebesgue endpoint before dominated differentiation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.causalConvolutionFirstDerivative (U A ρ : ℝ → ℝ)
    (hU : Continuous U) (hA : Measurable A)
    (hU0 : ∀ t ≤ 0, U t = 0) (hA0 : ∀ t < 0, A t = 0)
    (hDeriv : ∀ t ≠ 0, HasDerivAt U (A t) t)
    (s x : ℝ) (hx : 0 < x) (hxs : x < s) (K : ℝ≥0)
    (hUL : LipschitzOnWith K U (Iic s))
    (hρ : IntegrableOn ρ (Ioo (0:ℝ) s)) :
    HasDerivAt (fun t => ∫ u in Ioo (0 : ℝ) t, ρ u*U (t-u))
      (∫ u in Ioo (0 : ℝ) x, ρ u*A (x-u)) x := by sorry
