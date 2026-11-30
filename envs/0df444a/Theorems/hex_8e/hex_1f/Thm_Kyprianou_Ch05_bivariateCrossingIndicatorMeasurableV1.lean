-- Prove2me | Theorems.hex_8e.hex_1f.Thm_Kyprianou_Ch05_bivariateCrossingIndicatorMeasurableV1
-- name    : Kyprianou.Ch05.bivariateCrossingIndicatorMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:59:28.169439+00:00
-- url     : https://prove2.me/theorems/8e1fcb74-83a6-5299-9870-8db948c4bb2f
-- title:
--   bivariateCrossingIndicatorMeasurableV1
-- statement:
--   The bivariate rectangle crossing indicator is jointly Borel measurable.
-- source:
--   Kyprianou (2006), Exercise 5.4, equation (S.8).

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateCrossingIndicatorMeasurableV1
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      if p.2.1 ∈ T ∧ p.1.1 ∈ S ∧ x-p.1.2 ∈ B ∧
        p.1.2+p.2.2-x ∈ A ∧ p.1.2 ≤ x ∧ x < p.1.2+p.2.2
      then (1 : ENNReal) else 0) := by sorry
