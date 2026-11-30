-- Prove2me | Theorems.hex_c2.hex_50.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:06.721813+00:00
-- url     : https://prove2.me/theorems/c250cebd-3f70-5fae-bc31-8c54d0d6d990
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants lintegral inv one add sq sq lt top e38ed989e3dd: P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants lintegral inv one add
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants lintegral inv one add sq sq lt top e38ed989e3dd construction uses the P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants lintegral inv one add sq sq lt top e38ed989e3dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L45-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L45-L79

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd (c : ℝ) :
    ∫⁻ y : Fin 1 → ℂ, ENNReal.ofReal (c * ((1 + ‖y 0‖ ^ 2) ^ 2)⁻¹) < ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtInhabitants».«lintegral_inv_one_add_sq_sq_lt_top» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd
