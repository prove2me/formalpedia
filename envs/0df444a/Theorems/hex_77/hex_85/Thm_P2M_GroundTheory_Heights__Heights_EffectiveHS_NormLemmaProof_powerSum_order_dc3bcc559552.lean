-- Prove2me | Theorems.hex_77.hex_85.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:25.992432+00:00
-- url     : https://prove2.me/theorems/77851c8e-22c5-5eb8-921c-757540620586
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum order dc3bcc559552: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum order dc3bcc559552
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum order dc3bcc559552 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof power Sum order dc3bcc559552 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L387-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L387-L438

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552 {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ} {u : MS → ℂ}
    {m : ℕ} (hB : IsOpen B) (hcov : IsCoveringOfDegree z B δ)
    (horder : ∀ p, z p = 0 → OrderGT z u p m) (h0B : (0 : Fin n → ℂ) ∈ B) (v : Fin n → ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℂ), ‖∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j‖ ≤ K * ‖t‖ ^ (m * j + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«powerSum_order» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552
