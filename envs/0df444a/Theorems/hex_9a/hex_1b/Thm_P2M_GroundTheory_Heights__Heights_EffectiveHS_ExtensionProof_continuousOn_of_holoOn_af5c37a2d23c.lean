-- Prove2me | Theorems.hex_9a.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:21.919636+00:00
-- url     : https://prove2.me/theorems/9a1bb705-51e0-4c09-a0c9-d4763b6d0671
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Extension Proof continuous On of holo On af5c37a2d23c: P2 M Ground Theory Heights  Heights Effective HS Extension Proof continuous On of holo On af5c37
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Extension Proof continuous On of holo On af5c37a2d23c construction uses the P2 M Ground Theory Heights  Heights Effective HS Extension Proof continuous On of holo On af5c37a2d23c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtension.lean#L39-L42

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c (A : FinHolAtlas D U) (k : Fin A.n) {f : U → ℂ}
    (h : A.HoloOn (A.chart k).source f) :
    ContinuousOn (f ∘ (A.chart k).symm) (A.chart k).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtensionProof».«continuousOn_of_holoOn» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c
