-- Prove2me | Theorems.hex_d8.hex_5b.Thm_Kyprianou_Ch08_StageB_exercise8_7_iv_unboundedOriginPointReturn
-- name    : Kyprianou.Ch08.StageB.exercise8_7_iv_unboundedOriginPointReturn
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:18:10.704054+00:00
-- url     : https://prove2.me/theorems/d85b7097-c4d7-5ddf-a078-3e447b9f7edb
-- title:
--   Exercise 8.7(iv): unbounded-variation origin point return
-- statement:
--   For the actual Chapter 8 spectrally negative Lévy model of unbounded variation, the positive-time zero-return clock is zero almost surely. Consequently its discounted point-return transform at the origin is one for every discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_65.hex_93.Thm_Kyprianou_Ch08_StageB_zeroClockFromEarlySignOscillation
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.exercise8_7_iv_unboundedOriginPointReturn (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (hUBV : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    (∀ᵐ w ∂P, hitNegative D.X 0 w = 0) ∧
      ∀ p : ℝ, (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) = 1 := by sorry
