-- Prove2me | Theorems.hex_b0.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:01.349667+00:00
-- url     : https://prove2.me/theorems/b0c105d6-bb87-5829-89f7-606c64433e13
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of power Sum eq zero 457b42b342e7: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of power Sum eq z
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of power Sum eq zero 457b42b342e7 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of power Sum eq zero 457b42b342e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L13-L48

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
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
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7 {α : Type*} (s : Finset α) (a : α → ℂ)
    (h : ∀ j : ℕ, 1 ≤ j → ∑ i ∈ s, a i ^ j = 0) : ∀ i ∈ s, a i = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«eq_zero_of_powerSum_eq_zero» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7
