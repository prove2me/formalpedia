-- Prove2me | Theorems.hex_9e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:00.314797+00:00
-- url     : https://prove2.me/theorems/9e3938fe-0f57-5faa-9039-42fe8c97858b
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof r Sq nonneg c4d46a3fabf2: P2 M Ground Theory Heights  Heights Effective HS Extension Proof r Sq nonneg c4d46a3fabf2
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof r Sq nonneg c4d46a3fabf2 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof r Sq nonneg c4d46a3fabf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L134-L135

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2 {N : ℕ} (c : Fin D → Fin N → ℂ) : 0 ≤ rSq c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«rSq_nonneg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_rSq_nonneg_c4d46a3fabf2
