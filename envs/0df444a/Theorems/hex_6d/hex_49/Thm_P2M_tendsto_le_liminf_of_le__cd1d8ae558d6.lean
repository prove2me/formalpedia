-- Prove2me | Theorems.hex_6d.hex_49.Thm_P2M_tendsto_le_liminf_of_le__cd1d8ae558d6
-- name    : P2M_tendsto_le_liminf_of_le__cd1d8ae558d6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:28.179176+00:00
-- url     : https://prove2.me/theorems/6d49063e-bbc7-5871-83cf-280e1ebb1e0d
-- title:
--   P2 M tendsto le liminf of le  cd1d8ae558d6: P2 M tendsto le liminf of le  cd1d8ae558d6
-- statement:
--   Helper lemma: if u → L and u ≤ v pointwise with v bounded below,
--   and liminf v < ⊤ (in EReal sense), then L ≤ liminf v.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L961-L1000
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L961-L1000

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
set_option maxHeartbeats 400000

theorem P2M_tendsto_le_liminf_of_le__cd1d8ae558d6 {u v : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L))
    (h : ∀ n, u n ≤ v n)
    (hv_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v)
    (hv_liminf_ereal_ne_top : Filter.liminf (fun n => (v n : EReal)) Filter.atTop ≠ ⊤) :
    L ≤ Filter.liminf v Filter.atTop := by sorry

alias «tendsto_le_liminf_of_le'» := P2M_tendsto_le_liminf_of_le__cd1d8ae558d6
