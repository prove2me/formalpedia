-- Prove2me | Theorems.hex_a4.hex_72.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:29.384876+00:00
-- url     : https://prove2.me/theorems/a472ee4b-fe30-5651-8b13-d9da59731e33
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof cont On e 1d64a2b4cf8d: P2 M Ground Theory Heights  Heights Effective HS Extension Proof cont On e 1d64a2b4cf8d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof cont On e 1d64a2b4cf8d construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof cont On e 1d64a2b4cf8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L80-L82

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d (X : EmbDatum D) (i : Fin X.N) (k : Fin X.A.n) :
    ContinuousOn (X.e i k ∘ (X.A.chart k).symm) (X.A.chart k).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«contOn_e» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
