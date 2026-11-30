-- Prove2me | Theorems.hex_cd.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:30.375175+00:00
-- url     : https://prove2.me/theorems/cd7ecd38-afae-5fe8-95dd-e94c55971394
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot jac comp analytic At 18b3e4768b8e: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot jac comp analytic At 18
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot jac comp analytic At 18b3e4768b8e construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot jac comp analytic At 18b3e4768b8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L65-L84

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e (A : FinHolAtlas 1 U) (j k i : Fin A.n) {y : Fin 1 → ℂ}
    (hy : y ∈ (A.chart i).target) (hj : (A.chart i).symm y ∈ (A.chart j).source)
    (hk : (A.chart i).symm y ∈ (A.chart k).source) :
    AnalyticAt ℂ (fun y => jac A j k ((A.chart i).symm y)) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«jac_comp_analyticAt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_jac_comp_analyticAt_18b3e4768b8e
