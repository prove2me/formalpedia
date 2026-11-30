-- Prove2me | Theorems.hex_4f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:24.833492+00:00
-- url     : https://prove2.me/theorems/4fb27ae9-c879-520f-94e2-eca53f1f5ce7
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral const mul 79c62b350026: P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral const mul 79c62b
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral const mul 79c62b350026 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral const mul 79c62b350026 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L48-L53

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026 (A : FinHolAtlas D U) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Fin A.n → U → ℝ≥0∞) :
    chartIntegral A (fun k x => c * f k x) = c * chartIntegral A f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«chartIntegral_const_mul» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_const_mul_79c62b350026
