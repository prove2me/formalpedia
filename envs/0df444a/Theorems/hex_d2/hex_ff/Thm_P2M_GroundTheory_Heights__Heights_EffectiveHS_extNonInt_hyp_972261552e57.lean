-- Prove2me | Theorems.hex_d2.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_extNonInt_hyp_972261552e57
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_extNonInt_hyp_972261552e57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:17.367999+00:00
-- url     : https://prove2.me/theorems/d2ff0bd1-6bb5-55a2-aae8-8eaa0bcb6321
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS ext Non Int hyp 972261552e57: P2 M Ground Theory Heights  Heights Effective HS ext Non Int hyp 972261552e57
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS ext Non Int hyp 972261552e57 construction uses the P2 M Ground Theory Heights  Heights Effective HS ext Non Int hyp 972261552e57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L107-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExt.lean#L107-L152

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
open ExtInhabitants

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_extNonInt_hyp_972261552e57 :
    (∀ k, ContinuousOn (exZdz k ∘ (exEmb.A.chart k).symm) (exEmb.A.chart k).target) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source,
      exZdz k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ 3 * exZdz l x) ∧
    chartIntegral exEmb.A (fun k y => ENNReal.ofReal (2 ^ 1 * ‖exZdz k y‖ ^ 2 *
      Real.exp (-exEmb.wt 3 k y) * extFactor 1 1 0 (extEv exZ k y))) < ⊤ ∧ exZdz ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«extNonInt_hyp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_extNonInt_hyp_972261552e57
