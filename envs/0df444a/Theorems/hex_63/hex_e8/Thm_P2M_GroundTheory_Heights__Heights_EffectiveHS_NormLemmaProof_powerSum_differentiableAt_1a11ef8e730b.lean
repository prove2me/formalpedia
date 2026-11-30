-- Prove2me | Theorems.hex_63.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:20.141318+00:00
-- url     : https://prove2.me/theorems/63e84b49-07ad-4ea5-a167-035ba8876d33
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum differentiable At 1a11ef8e730b: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum differentiable A
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum differentiable At 1a11ef8e730b construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum differentiable At 1a11ef8e730b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L325-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L325-L346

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
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ}
    {u : MS → ℂ} (hB : IsOpen B) (hcov : IsCoveringOfDegree z B δ) (hu : HolomorphicAlong z u)
    (v : Fin n → ℂ) (j : ℕ) {t₀ : ℂ} (ht₀ : t₀ • v ∈ B) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j) t₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«powerSum_differentiableAt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b
