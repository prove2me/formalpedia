-- Prove2me | Theorems.hex_d0.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:30.298508+00:00
-- url     : https://prove2.me/theorems/d03a7cce-727e-5d5f-a796-482e502b655f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof one le factor b9481a3a0cc0: P2 M Ground Theory Heights  Heights Effective HS Extension Proof one le factor b9481a3a0cc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof one le factor b9481a3a0cc0 construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof one le factor b9481a3a0cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L174-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L174-L225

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0 {ε δ t : ℝ} (hε : 0 < ε) (hδε : δ ^ 2 ≤ ε ^ 2) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hpos : 0 < t + δ ^ 2) (hD : 1 ≤ D) :
    1 ≤ 2 * Real.exp 1 * (1 + ε ^ 2) ^ D * extFactor D ε δ t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«one_le_factor» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0
