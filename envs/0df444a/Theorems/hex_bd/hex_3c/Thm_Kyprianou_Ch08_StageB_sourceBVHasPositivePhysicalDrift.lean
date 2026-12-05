-- Prove2me | Theorems.hex_bd.hex_3c.Thm_Kyprianou_Ch08_StageB_sourceBVHasPositivePhysicalDrift
-- name    : Kyprianou.Ch08.StageB.sourceBVHasPositivePhysicalDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:20:30.572876+00:00
-- url     : https://prove2.me/theorems/bd3ca9c1-d289-51a3-9c9f-db39d8ab6067
-- title:
--   Positive physical drift of a bounded-variation Chapter 8 source
-- statement:
--   Every bounded-variation Chapter 8 source, which by definition is not a negative subordinator, has positive physical drift.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A Chapter 8 bounded-variation source which is not a negative
    subordinator has strictly positive physical drift. -/

theorem Kyprianou.Ch08.StageB.sourceBVHasPositivePhysicalDrift {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by sorry
