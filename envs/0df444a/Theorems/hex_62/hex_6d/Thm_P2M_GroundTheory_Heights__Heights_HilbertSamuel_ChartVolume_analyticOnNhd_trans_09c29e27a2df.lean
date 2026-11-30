-- Prove2me | Theorems.hex_62.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:28.385073+00:00
-- url     : https://prove2.me/theorems/626d3c0f-2713-59df-93ee-5c0e356cdb23
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume analytic On Nhd trans 09c29e27a2df: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume analytic On Nhd trans 09c29e27a2df
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume analytic On Nhd trans 09c29e27a2df construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume analytic On Nhd trans 09c29e27a2df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L27-L29

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df (A : FinHolAtlas e X) (j i : Fin A.n) :
    AnalyticOnNhd ℂ (trans A j i) (overlap A j i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«analyticOnNhd_trans» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df
