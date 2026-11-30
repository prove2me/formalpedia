-- Prove2me | Theorems.hex_7c.hex_26.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_extShell_hyp_98e12d9abb57
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_extShell_hyp_98e12d9abb57
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:40.342695+00:00
-- url     : https://prove2.me/theorems/7c260dc5-6c3a-4b43-bbdf-7ca5a7b6fcac
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS ext Shell hyp 98e12d9abb57: P2 M Ground Theory Heights  Heights Effective HS ext Shell hyp 98e12d9abb57
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS ext Shell hyp 98e12d9abb57 construction uses the P2 M Ground Theory Heights  Heights Effective HS ext Shell hyp 98e12d9abb57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExtDelta.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/InhabitantsExtDelta.lean#L23-L38

import Mathlib
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Definitions.hex_c1.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
import Definitions.hex_be.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
import Definitions.hex_45.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtBergman
import Definitions.hex_dc.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExtDelta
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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_extShell_hyp_98e12d9abb57 : IsOpen (univ : Set exEmb.U) ∧ exZ.S ⊆ univ ∧
    (∀ k, ContinuousOn (exOne k ∘ (exEmb.A.chart k).symm)
      ((exEmb.A.chart k).target ∩ (exEmb.A.chart k).symm ⁻¹' univ)) ∧
    (∀ k l, ∀ x ∈ (exEmb.A.chart k).source ∩ (exEmb.A.chart l).source ∩ univ,
      exOne k x = jac exEmb.A k l x * exEmb.L₂.g k l x * exEmb.L.g k l x ^ (1 + 2) * exOne l x) ∧
    (∀ x ∈ exZ.S, exOne (chartIdx exEmb.A x) x =
      (fun _ => (1 : ℂ)) x * sJac exEmb.A exZ.s (chartIdx exEmb.A x) x) ∧ exZ.S.Nonempty := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«extShell_hyp» := P2M_GroundTheory_Heights__Heights_EffectiveHS_extShell_hyp_98e12d9abb57
