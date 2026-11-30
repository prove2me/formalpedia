-- Prove2me | Theorems.hex_b2.hex_61.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurable_extFactor_9696d90d035e
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurable_extFactor_9696d90d035e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:28.412288+00:00
-- url     : https://prove2.me/theorems/b2610b96-c48c-51aa-b33c-81317b28a96f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable ext Factor 9696d90d035e: P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable ext Factor 9696d90d035e
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable ext Factor 9696d90d035e construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof measurable ext Factor 9696d90d035e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L114-L116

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurable_extFactor_9696d90d035e (D : ℕ) (ε δ : ℝ) : Measurable (extFactor D ε δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«measurable_extFactor» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_measurable_extFactor_9696d90d035e
