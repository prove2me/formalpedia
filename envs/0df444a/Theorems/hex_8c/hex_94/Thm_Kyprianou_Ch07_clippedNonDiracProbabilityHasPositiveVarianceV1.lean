-- Prove2me | Theorems.hex_8c.hex_94.Thm_Kyprianou_Ch07_clippedNonDiracProbabilityHasPositiveVarianceV1
-- name    : Kyprianou.Ch07.clippedNonDiracProbabilityHasPositiveVarianceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:46:55.970466+00:00
-- url     : https://prove2.me/theorems/8c941f21-842f-54cd-aa8e-2a2bb465b9ed
-- title:
--   A bounded clip of a non-Dirac real law has positive variance
-- statement:
--   Every non-Dirac real probability law has a bounded interval of positive mass whose normalized restriction is still a probability law with strictly positive variance.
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

theorem Kyprianou.Ch07.clippedNonDiracProbabilityHasPositiveVarianceV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : ∀ x : ℝ, M ≠ Measure.dirac x) :
    ∃ R : ℝ, 0 < R ∧
      let S := Ioo (-R) R
      let N := (M S)⁻¹ • M.restrict S
      0 < M S ∧ IsProbabilityMeasure N ∧
        (∀ᵐ x ∂N, |x| ≤ R) ∧
        0 < ∫ x, (x - ∫ y, y ∂N)^2 ∂N := by
  sorry
