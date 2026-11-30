-- Prove2me | Theorems.hex_a9.hex_aa.Thm_Kyprianou_Ch06_WorkerA_brownianPassageHalfStableConstructionData
-- name    : Kyprianou.Ch06.WorkerA.brownianPassageHalfStableConstructionData
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:23:01.0022+00:00
-- url     : https://prove2.me/theorems/a9aa9259-5cdb-521f-9664-19ff3763ef1a
-- title:
--   Brownian passage half-stable clock with exact measurable construction data
-- statement:
--   The standard Brownian first-passage clock is a measurable-coordinate genuine Lévy process with nonnegative and almost surely monotone paths, the exact half-stable Laplace formula and the exact principal-square-root characteristic formula.
-- source:
--   Kyprianou (2006), Chapter 1 and Exercise 6.1.

import Theorems.hex_c0.hex_0d.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcessZeroBoundaryV2
import Theorems.hex_f6.hex_9d.Thm_Kyprianou_Ch01_brownianFirstPassageCharacteristicComplexSqrtPublic
import Theorems.hex_0c.hex_c4.Thm_Kyprianou_Ch01_zeroBoundaryPassageClockMeasurableV1
import Theorems.hex_fd.hex_b5.Thm_Kyprianou_Ch02_levyMonotoneOfNonnegativeMarginalsV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.brownianPassageHalfStableConstructionData {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : NNReal → Omega → Real)
    (hB : Kyprianou.Ch01.IsLinearBrownian P B 1 0)
    (hMeas : ∀ t, Measurable (B t))
    (hContinuous : ∀ w, Continuous (fun t => B t w)) :
    ∃ T : NNReal → Omega → Real,
      IsLevyProcess T P ∧ (∀ t, Measurable (T t)) ∧
      (∀ w t, 0 ≤ T t w) ∧
      (∀ᵐ w ∂P, Monotone (fun t => T t w)) ∧
      (∀ (t : NNReal) (q : Real), 0 ≤ q →
        Integrable (fun w => Real.exp (-q * T t w)) P ∧
        (∫ w, Real.exp (-q * T t w) ∂P) =
          Real.exp (-(t : Real) * Real.sqrt (2*q))) ∧
      (∀ (t : NNReal) (xi : Real), charFun (P.map (T t)) xi =
        Complex.exp (-(t : Complex) * Complex.sqrt ((-2 : Complex)*Complex.I*(xi : Complex)))) := by
  sorry
