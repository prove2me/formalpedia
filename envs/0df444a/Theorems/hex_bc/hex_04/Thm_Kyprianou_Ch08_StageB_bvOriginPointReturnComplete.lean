-- Prove2me | Theorems.hex_bc.hex_04.Thm_Kyprianou_Ch08_StageB_bvOriginPointReturnComplete
-- name    : Kyprianou.Ch08.StageB.bvOriginPointReturnComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:39.006609+00:00
-- url     : https://prove2.me/theorems/bc045a24-61b6-5de5-ad5b-bb0d73081eb6
-- title:
--   Exact 8.7(iv) BV origin discounted point return on complete sources
-- statement:
--   For the original bounded-variation Chapter 8 spectrally negative Lévy reserve on a complete probability space, the actual discounted zero-return transform at every nonnegative discount is one minus the critical slope divided by physical drift.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_bd.hex_3c.Thm_Kyprianou_Ch08_StageB_sourceBVHasPositivePhysicalDrift
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_8b.hex_4f.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_full_levy_sfinite
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_a6.hex_ee.Thm_Kyprianou_Ch08_StageB_strictLowerStoppedTimeDeficitProductComplete
import Theorems.hex_f4.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageLIntegralActual
import Theorems.hex_6a.hex_6e.Thm_Kyprianou_Ch08_StageB_bvActualDiscountedReturnPayoff
import Theorems.hex_87.hex_22.Thm_Kyprianou_Ch08_StageB_bvZeroReserveAllTimeRuinPayoff
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_35.hex_81.Thm_Kyprianou_Ch08_StageB_bvExponentNegativeDeficitEveryNonnegative
import Theorems.hex_8b.hex_00.Thm_Kyprianou_Ch08_StageB_bvTiltedFirstMomentFromRightSlope
import Theorems.hex_48.hex_76.Thm_Kyprianou_Ch08_StageB_discountedPointIntegrableComplete
import Mathlib.Tactic.FieldSimp

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Exact bounded-variation origin case of Exercise 8.7(iv) on a
    complete probability space, for every nonnegative discount. -/

theorem Kyprianou.Ch08.StageB.bvOriginPointReturnComplete (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (p : ℝ) (hp : 0 ≤ p)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    Integrable (fun w => discountedAt p (hitNegative D.X 0 w)) P ∧
      (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) =
        1-selectedRightSlope ψ (Phi ψ p) / bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by sorry
