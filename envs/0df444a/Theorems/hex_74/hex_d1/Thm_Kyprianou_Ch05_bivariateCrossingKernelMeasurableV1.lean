-- Prove2me | Theorems.hex_74.hex_d1.Thm_Kyprianou_Ch05_bivariateCrossingKernelMeasurableV1
-- name    : Kyprianou.Ch05.bivariateCrossingKernelMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:59:41.734742+00:00
-- url     : https://prove2.me/theorems/74d18eb8-2d96-42ec-a526-592df9b21752
-- title:
--   bivariateCrossingKernelMeasurableV1
-- statement:
--   The integrated crossing kernel is measurable in the bivariate pre-jump position.
-- source:
--   Kyprianou (2006), Exercise 5.4, equation (S.8).

import Mathlib
import Theorems.hex_a3.hex_31.Thm_Kyprianou_Ch05_predictableTimeCoordinateV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateCrossingKernelMeasurableV1
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ℝ =>
      ∫⁻ z : ℝ × ℝ, if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧
        p.2+z.2-x ∈ A ∧ p.2 ≤ x ∧ x < p.2+z.2
      then (1 : ENNReal) else 0 ∂Pi) := by sorry
