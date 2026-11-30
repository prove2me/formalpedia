-- Prove2me | Theorems.hex_bf.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:58.514887+00:00
-- url     : https://prove2.me/theorems/bf921a7f-e1f8-5529-832e-e8e458cebca4
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem dens b8c02a1a1004: P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem dens b8c02a1a1004
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem dens b8c02a1a1004 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof aem dens b8c02a1a1004 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L118-L125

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004 (Z : ZeroDatum X) (m : ℕ) (k : Fin X.A.n) (u : X.U → ℂ)
    (hu : ContinuousOn (u ∘ (X.A.chart k).symm) (X.A.chart k).target) (w : ℝ → ℝ)
    (hw : Measurable w) :
    AEMeasurable (fun y => ENNReal.ofReal (2 ^ D * ‖u ((X.A.chart k).symm y)‖ ^ 2 *
      Real.exp (-X.wt m k ((X.A.chart k).symm y)) * w (extEv Z k ((X.A.chart k).symm y))))
      (volume.restrict (piece X.A k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«aem_dens» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
