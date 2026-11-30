-- Prove2me | Theorems.hex_9e.hex_18.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:23.841206+00:00
-- url     : https://prove2.me/theorems/9e18d8e4-eca5-57e2-a49a-34325559c161
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral mono a888a0536f83: P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral mono a888a0536f83
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral mono a888a0536f83 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral mono a888a0536f83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L44-L46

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83 (A : FinHolAtlas D U) {f g : Fin A.n → U → ℝ≥0∞}
    (h : ∀ k x, f k x ≤ g k x) : chartIntegral A f ≤ chartIntegral A g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«chartIntegral_mono» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_mono_a888a0536f83
