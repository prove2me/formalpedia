-- Prove2me | Theorems.hex_a7.hex_74.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_complete
-- name    : Kyprianou.Ch08.StageB.overshoot_transform_regularity_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:57.220667+00:00
-- url     : https://prove2.me/theorems/a774e05f-08fa-5bf1-ad1b-088a655e9b40
-- title:
--   Separate regularity of the actual downcrossing transform
-- statement:
--   On the complete source sample space the actual overshoot transform is analytic in positive tilt and jointly separately continuous in each nonnegative parameter.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_93.hex_a8.Thm_Kyprianou_Ch08_StageB_actual_down_overshoot_clock
import Theorems.hex_43.hex_28.Thm_Kyprianou_Ch08_StageB_weighted_negative_tilt_analytic
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.overshoot_transform_regularity_complete (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x : ℝ) :
    let L (p c : ℝ) := ∫ w, downEsscherPayoff D.X p c x w ∂P
    (∀ p c : ℝ, 0 ≤ p → 0 ≤ c → Integrable (downEsscherPayoff D.X p c x) P) ∧
    (∀ p ≥ 0, AnalyticOnNhd ℝ (L p) (Ioi 0) ∧ ContinuousOn (L p) (Ici 0)) ∧
    (∀ c ≥ 0, ContinuousOn (fun p => L p c) (Ici 0)) := by sorry
