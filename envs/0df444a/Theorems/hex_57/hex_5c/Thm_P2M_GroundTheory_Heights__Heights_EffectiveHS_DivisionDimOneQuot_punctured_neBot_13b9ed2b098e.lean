-- Prove2me | Theorems.hex_57.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:24.332805+00:00
-- url     : https://prove2.me/theorems/575cdc00-eb5c-50f9-a292-43d801be7514
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot punctured ne Bot 13b9ed2b098e: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot punctured ne Bot 13b9ed2b09
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot punctured ne Bot 13b9ed2b098e construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot punctured ne Bot 13b9ed2b098e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L46-L54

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e (A : FinHolAtlas 1 U) (x : U) : (𝓝[≠] x).NeBot := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«punctured_neBot» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_punctured_neBot_13b9ed2b098e
