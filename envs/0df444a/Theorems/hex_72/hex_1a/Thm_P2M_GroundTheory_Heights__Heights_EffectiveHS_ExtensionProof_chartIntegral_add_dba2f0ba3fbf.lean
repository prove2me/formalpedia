-- Prove2me | Theorems.hex_72.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:00.241395+00:00
-- url     : https://prove2.me/theorems/721accaa-4379-5501-8af5-db57942e869d
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral add dba2f0ba3fbf: P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral add dba2f0ba3fbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral add dba2f0ba3fbf construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof chart Integral add dba2f0ba3fbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L55-L60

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf (A : FinHolAtlas D U) (f g : Fin A.n → U → ℝ≥0∞)
    (hf : ∀ k, AEMeasurable (fun y => f k ((A.chart k).symm y)) (volume.restrict (piece A k))) :
    chartIntegral A (fun k x => f k x + g k x) = chartIntegral A f + chartIntegral A g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«chartIntegral_add» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_chartIntegral_add_dba2f0ba3fbf
