-- Prove2me | Theorems.hex_d3.hex_4b.Thm_Kyprianou_Ch07_centeredUniformLawShiftMomentsAndSpectralGapV1
-- name    : Kyprianou.Ch07.centeredUniformLawShiftMomentsAndSpectralGapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:46:52.136226+00:00
-- url     : https://prove2.me/theorems/d34ba255-a61a-5908-b6e4-d3827ebd8725
-- title:
--   Centered uniform law supplies moments and a uniform spectral gap
-- statement:
--   The normalized centered bounded uniform law is supported on its interval, has the expected translated first three moments, and has a uniform strict characteristic-modulus gap outside every neighbourhood of zero.
-- source:
--   Kyprianou (2006), Theorem 7.4; moment-preserving smoothing.

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.centeredUniformLawShiftMomentsAndSpectralGapV1 (a : ℝ) (ha : 0 < a) :
    let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
    IsProbabilityMeasure U ∧ (∀ᵐ x ∂U, |x| ≤ a) ∧
      (∀ c : ℝ, let Q := U.map (fun x : ℝ => c+x)
        (∫ x, x ∂Q)=c ∧ (∫ x, x^2 ∂Q)=c^2+a^2/3 ∧ (∫ x, x^3 ∂Q)=c^3+3*c*(a^2/3)) ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ θ : ℝ, η ≤ |θ| → ‖charFun U θ‖ ≤ q := by
  sorry
