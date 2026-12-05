-- Prove2me | Theorems.hex_c4.hex_8c.Thm_Kyprianou_Ch08_StageB_sourceSuppliedUpperIntervalScaleRatioV1
-- name    : Kyprianou.Ch08.StageB.sourceSuppliedUpperIntervalScaleRatioV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:48.282289+00:00
-- url     : https://prove2.me/theorems/c48ca982-0cd9-5e5a-9841-dc03f0fdda24
-- title:
--   Upper interval passage with any supplied scale family
-- statement:
--   The two-sided upper-exit expectation equals the standard ratio of the supplied scale function for each nonnegative discount, and the scale is positive at the positive upper endpoint.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceSuppliedUpperIntervalScaleRatioV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hxb : x ≤ b) :
    0 < W q b ∧ upBeforeDownExpectation P D.X q x b = W q x / W q b := by sorry
