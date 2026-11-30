-- Prove2me | Theorems.hex_d4.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_one_add_pow_three_le_57bd381f7434
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_one_add_pow_three_le_57bd381f7434
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:24.24613+00:00
-- url     : https://prove2.me/theorems/d4d73cff-4349-4c31-bf77-32daa3372618
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants one add pow three le 57bd381f7434: P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants one add pow three le 57bd381f7434
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants one add pow three le 57bd381f7434 construction uses the P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants one add pow three le 57bd381f7434 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L41-L43

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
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
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_one_add_pow_three_le_57bd381f7434 (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 3 ≤ 4 * (1 + t ^ 2) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtInhabitants».«one_add_pow_three_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_one_add_pow_three_le_57bd381f7434
