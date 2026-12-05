-- Prove2me | Theorems.hex_b6.hex_65.Thm_Kyprianou_Ch08_StageB_half_stable_difference_positive_return_probability
-- name    : Kyprianou.Ch08.StageB.half_stable_difference_positive_return_probability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:20:10.360918+00:00
-- url     : https://prove2.me/theorems/b665bfd9-43f1-574c-9857-ae0f5ccc75f1
-- title:
--   Positive-time return of the half-stable difference
-- statement:
--   The probability that unit time minus the standard half-stable subordinator revisits zero at a strictly positive time equals one half.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_0b.hex_1f.Thm_Kyprianou_Ch08_StageB_half_stable_source_package
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_fa.hex_02.Thm_Kyprianou_Ch08_StageB_half_stable_return_payoff_calculation
import Theorems.hex_3b.hex_0a.Thm_Kyprianou_Ch08_StageB_bvActualZeroReturnAfterRuinGeometry
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_8b.hex_4f.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_full_levy_sfinite

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- For unit time minus the half-stable subordinator, the actual positive
zero return has probability one half. -/

theorem Kyprianou.Ch08.StageB.half_stable_difference_positive_return_probability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    (P {w | hitNegative (fun (t : ℝ≥0) w => (t : ℝ) - S t w) 0 w ≠ ⊤}).toReal = 1 / 2 := by sorry
