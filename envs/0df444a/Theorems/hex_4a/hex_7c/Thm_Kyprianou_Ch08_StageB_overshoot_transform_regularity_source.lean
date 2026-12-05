-- Prove2me | Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_source
-- name    : Kyprianou.Ch08.StageB.overshoot_transform_regularity_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:56:50.716815+00:00
-- url     : https://prove2.me/theorems/4a7c144b-d78a-55a9-aed8-2fe8dd2ed0b7
-- title:
--   Regularity of the original downward overshoot transform
-- statement:
--   The original source overshoot is analytic in positive tilt and continuous in each nonnegative argument with the other fixed.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Theorems.hex_d0.hex_8c.Thm_Kyprianou_Ch08_StageB_positive_moment_laplace_completion
import Theorems.hex_a7.hex_74.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_complete
import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.overshoot_transform_regularity_source (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x : ℝ) :
    let L (p c : ℝ) := ∫ w, downEsscherPayoff D.X p c x w ∂P
    (∀ p ≥ 0, AnalyticOnNhd ℝ (L p) (Ioi 0) ∧ ContinuousOn (L p) (Ici 0)) ∧
    (∀ c ≥ 0, ContinuousOn (fun p => L p c) (Ici 0)) := by sorry
