-- Prove2me | Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
-- name    : Kyprianou.Ch08.StageB.source_killed_interval_density_nonnegative_all_q
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:33:46.965868+00:00
-- url     : https://prove2.me/theorems/c1e89196-2c20-540b-8507-e512e17c19b2
-- title:
--   The killed interval scale density is nonnegative at discount zero as well
-- statement:
--   For an arbitrary source scale family, the killed interval density is nonnegative throughout the interval for every nonnegative discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_27.hex_62.Thm_Kyprianou_Ch08_StageB_p2m87_qpos_interval_density_nonneg
import Theorems.hex_dc.hex_16.Thm_Kyprianou_Ch08_StageB_qzero_scale_denominator_positive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.source_killed_interval_density_nonnegative_all_q (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q r b y : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) (hy : y ∈ Icc 0 b) :
    0 ≤ killedIntervalDensity (W q) b r y := by sorry
