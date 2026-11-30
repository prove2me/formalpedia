-- Prove2me | Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:06.63016+00:00
-- url     : https://prove2.me/theorems/5c28519f-0590-598d-a3cb-fd532d35419a
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants chart Integral flat c0e008d21732: P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants chart Integral flat c0e008d21732
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants chart Integral flat c0e008d21732 construction uses the P2 M Ground Theory Heights  Heights Effective HS Ext Inhabitants chart Integral flat c0e008d21732 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L24-L28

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732 (f : Fin (flatAtlas 1).n → (Fin 1 → ℂ) → ℝ≥0∞) :
    chartIntegral (flatAtlas 1) f = ∫⁻ y, f c0 y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtInhabitants».«chartIntegral_flat» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
