-- Prove2me | Theorems.hex_69.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:36.499093+00:00
-- url     : https://prove2.me/theorems/699c3692-22f4-51f9-9af4-7271993dbafa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq nonneg 5acc8821e37f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq nonneg 5acc8821e37f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq nonneg 5acc8821e37f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Pairing pt Norm Sq nonneg 5acc8821e37f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/BergmanSectionPairing.lean#L98-L101

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f (W : Weight L) (n : ℕ) (s : Fin A.n → X → ℂ) (x : X) :
    0 ≤ ptNormSq W n s x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPairing».«ptNormSq_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f
