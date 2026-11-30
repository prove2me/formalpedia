-- Prove2me | Theorems.hex_7c.hex_f2.Thm_Kyprianou_Ch06_Bridges_bivariateCharacteristicIntegralDeterminesMeasureV1
-- name    : Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:50:59.297843+00:00
-- url     : https://prove2.me/theorems/7cf2988b-776e-5b51-8a64-17a4a0e2f136
-- title:
--   Joint characteristic integrals determine bivariate measures
-- statement:
--   Joint characteristic integrals determine bivariate measures. Embed the time-position pair into two-dimensional Euclidean space and use characteristic-function uniqueness there, then map back through the measurable left inverse.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace
set_option autoImplicit false

/-- Joint characteristic integrals determine finite laws on nonnegative time and real position. -/
theorem Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1 (mu nu : Measure (NNReal × Real))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) ∂nu)) :
    mu = nu := by
  sorry
