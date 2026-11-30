-- Prove2me | Theorems.hex_77.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:00.285189+00:00
-- url     : https://prove2.me/theorems/778cb803-2757-55ce-9839-7e84cb0f6f09
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles kernel L sphere Point nonpos 8f970e5309ee: P2 M Ground Theory Heights  Heights Flag Bundles kernel L sphere Point nonpos 8f970e5309ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles kernel L sphere Point nonpos 8f970e5309ee construction uses the P2 M Ground Theory Heights  Heights Flag Bundles kernel L sphere Point nonpos 8f970e5309ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L60-L71

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1)
    (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) (φ₁ φ₂ : ℝ) :
    kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«kernelL_spherePoint_nonpos» := P2M_GroundTheory_Heights__Heights_FlagBundles_kernelL_spherePoint_nonpos_8f970e5309ee
