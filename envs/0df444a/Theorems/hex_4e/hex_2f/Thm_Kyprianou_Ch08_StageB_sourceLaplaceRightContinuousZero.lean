-- Prove2me | Theorems.hex_4e.hex_2f.Thm_Kyprianou_Ch08_StageB_sourceLaplaceRightContinuousZero
-- name    : Kyprianou.Ch08.StageB.sourceLaplaceRightContinuousZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:57.135688+00:00
-- url     : https://prove2.me/theorems/4e2fd9aa-3e43-5af7-80fc-c8ca28cf7c48
-- title:
--   Source Laplace exponent tends to zero from the right
-- statement:
--   The actual Chapter 8 SN source Laplace exponent tends to zero as the nonnegative Laplace argument approaches zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_bb.hex_b0.Thm_Kyprianou_Ch08_StageB_laplaceMGFRightLimitZero
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 8 source Laplace exponent tends to zero as the
    nonnegative Laplace argument decreases to zero. -/

theorem Kyprianou.Ch08.StageB.sourceLaplaceRightContinuousZero (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    Tendsto ψ (𝓝[>] 0) (𝓝 0) := by sorry
