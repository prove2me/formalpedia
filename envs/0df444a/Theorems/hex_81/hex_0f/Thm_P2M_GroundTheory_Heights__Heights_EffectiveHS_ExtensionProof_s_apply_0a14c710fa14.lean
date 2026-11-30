-- Prove2me | Theorems.hex_81.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:59.556897+00:00
-- url     : https://prove2.me/theorems/810f031a-1ae7-4ecf-99e4-ef3e8580c9f1
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof s apply 0a14c710fa14: P2 M Ground Theory Heights  Heights Effective HS Extension Proof s apply 0a14c710fa14
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof s apply 0a14c710fa14 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof s apply 0a14c710fa14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L88-L90

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14 (Z : ZeroDatum X) (i : Fin D) (k : Fin X.A.n) (y : X.U) :
    Z.s i k y = ∑ l, Z.c i l * X.e l k y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«s_apply» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14
