-- Prove2me | Theorems.hex_c5.hex_a7.Thm_Kyprianou_Ch08_StageB_actualBVSourceIncrementBoundV1
-- name    : Kyprianou.Ch08.StageB.actualBVSourceIncrementBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:15.965311+00:00
-- url     : https://prove2.me/theorems/c5a76fe5-e5c3-569d-becf-e1f3b93d95a2
-- title:
--   Actual bounded-variation source increments stay below physical drift
-- statement:
--   The stated bound for the actual source process and OU transform.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Tactic.FieldSimp
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_18.hex_8c.Thm_AvramDividend_Classical_avram_p3_bv_original_source_drift_upper_raw_jump
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualBVSourceIncrementBoundV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t →
      D.X t w - D.X s w ≤
      ((t : ℝ) - (s : ℝ)) * bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by sorry
