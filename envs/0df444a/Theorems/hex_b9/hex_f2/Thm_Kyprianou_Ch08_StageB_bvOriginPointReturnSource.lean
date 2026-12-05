-- Prove2me | Theorems.hex_b9.hex_f2.Thm_Kyprianou_Ch08_StageB_bvOriginPointReturnSource
-- name    : Kyprianou.Ch08.StageB.bvOriginPointReturnSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:40:42.873715+00:00
-- url     : https://prove2.me/theorems/b9f240e7-f073-50c7-b753-d109e6cc9bde
-- title:
--   Exercise 8.7(iv): exact bounded-variation origin point return
-- statement:
--   The actual Chapter 8 bounded-variation zero-return transform for every nonnegative discount equals one minus the finite right slope at the largest root divided by physical drift.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_bc.hex_04.Thm_Kyprianou_Ch08_StageB_bvOriginPointReturnComplete
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact bounded-variation origin case of Exercise 8.7(iv) for the
    original Chapter 8 probability space and every nonnegative discount. -/

theorem Kyprianou.Ch08.StageB.bvOriginPointReturnSource (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (p : ℝ) (hp : 0 ≤ p)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) =
      1-selectedRightSlope ψ (Phi ψ p) / bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by sorry
