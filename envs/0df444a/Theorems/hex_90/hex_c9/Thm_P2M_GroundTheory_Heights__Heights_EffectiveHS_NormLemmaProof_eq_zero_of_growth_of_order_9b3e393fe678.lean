-- Prove2me | Theorems.hex_90.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:14.803363+00:00
-- url     : https://prove2.me/theorems/90c96ed3-139f-46ee-b0ad-8900bfb0070e
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of growth of order 9b3e393fe678: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of growth of order
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of growth of order 9b3e393fe678 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof eq zero of growth of order 9b3e393fe678 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L50-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L50-L183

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678 {g : ℂ → ℂ} {F : Set ℂ} (hF : F.Finite)
    (hd : ∀ t ∉ F, DifferentiableAt ℂ g t) {A B : ℝ} {d : ℕ}
    (hA : ∀ t ∉ F, ‖g t‖ ≤ A * (1 + ‖t‖) ^ d)
    (hB : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g t‖ ≤ B * ‖t‖ ^ (d + 1)) :
    ∀ t ∉ F, g t = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«eq_zero_of_growth_of_order» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678
