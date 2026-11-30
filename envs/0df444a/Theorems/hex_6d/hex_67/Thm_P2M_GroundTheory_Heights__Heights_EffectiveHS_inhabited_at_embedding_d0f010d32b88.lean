-- Prove2me | Theorems.hex_6d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_inhabited_at_embedding_d0f010d32b88
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_inhabited_at_embedding_d0f010d32b88
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:26.516936+00:00
-- url     : https://prove2.me/theorems/6d6737e9-41d9-4d3f-ae7e-3b3fad9b54f9
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS inhabited at embedding d0f010d32b88: P2 M Ground Theory Heights  Heights Effective HS inhabited at embedding d0f010d32b88
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS inhabited at embedding d0f010d32b88 construction uses the P2 M Ground Theory Heights  Heights Effective HS inhabited at embedding d0f010d32b88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L292-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/Inhabitants.lean#L292-L296

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_inhabited_at_embedding_d0f010d32b88 :
    ∃ (X : EmbDatum 1) (Z : ZeroDatum X) (Y : SpaceDatum X 2), ResOnto Z Y ∧ Z.S.Nonempty := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«inhabited_at_embedding» := P2M_GroundTheory_Heights__Heights_EffectiveHS_inhabited_at_embedding_d0f010d32b88
