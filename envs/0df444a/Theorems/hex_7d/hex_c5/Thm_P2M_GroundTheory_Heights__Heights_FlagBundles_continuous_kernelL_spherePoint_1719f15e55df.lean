-- Prove2me | Theorems.hex_7d.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_kernelL_spherePoint_1719f15e55df
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_kernelL_spherePoint_1719f15e55df
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:48.839487+00:00
-- url     : https://prove2.me/theorems/7dc514f5-f18a-42c6-8320-4f7f05ae4787
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles continuous kernel L sphere Point 1719f15e55df: P2 M Ground Theory Heights  Heights Flag Bundles continuous kernel L sphere Point 1719f15e55df
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles continuous kernel L sphere Point 1719f15e55df construction uses the P2 M Ground Theory Heights  Heights Flag Bundles continuous kernel L sphere Point 1719f15e55df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L73-L83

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_kernelL_spherePoint_1719f15e55df {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1)
    (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) (hne : c₁ ≠ c₂) (φ₁ : ℝ) :
    Continuous (fun φ₂ => kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«continuous_kernelL_spherePoint» := P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_kernelL_spherePoint_1719f15e55df
