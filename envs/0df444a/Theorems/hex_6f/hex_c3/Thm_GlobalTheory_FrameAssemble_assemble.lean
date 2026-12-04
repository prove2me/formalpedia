-- Prove2me | Theorems.hex_6f.hex_c3.Thm_GlobalTheory_FrameAssemble_assemble
-- name    : GlobalTheory.FrameAssemble.assemble
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:32.104479+00:00
-- url     : https://prove2.me/theorems/6fc32474-08a2-58eb-bfc5-16b53c1b2a77
-- title:
--   Frame Assemble: assemble
-- statement:
--   The Frame Assemble construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L44-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFrameOrthogonalExtension.lean#L44-L107

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
open GlobalTheory GlobalTheory.FrameAssemble

theorem GlobalTheory.FrameAssemble.assemble : ∀ {n n₁ r₁ s₁ : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (θ₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (ι : Matrix (Fin n) (Fin n₁) ℂ) (C₁ : Matrix (Fin n₁) (Ix r₁ s₁) ℂ) (e f : Fin n → ℂ),
    (r₁ + 1) + (s₁ + 1) = n → IsFrame (ιᵀ * M * ι.map star) C₁ → θ₁ * C₁ = C₁ * Jm r₁ s₁ →
    θ * ι = ι * θ₁ → θ *ᵥ e = e → θ *ᵥ f = -f → e ⬝ᵥ M *ᵥ star e = 1 →
    f ⬝ᵥ M *ᵥ star f = -1 → e ⬝ᵥ M *ᵥ star f = 0 → f ⬝ᵥ M *ᵥ star e = 0 →
    (∀ u : Fin n₁ → ℂ, (ι *ᵥ u) ⬝ᵥ M *ᵥ star e = 0 ∧ (ι *ᵥ u) ⬝ᵥ M *ᵥ star f = 0 ∧
      e ⬝ᵥ M *ᵥ star (ι *ᵥ u) = 0 ∧ f ⬝ᵥ M *ᵥ star (ι *ᵥ u) = 0) →
    ∃ C : Matrix (Fin n) (Ix (r₁ + 1) (s₁ + 1)) ℂ, IsFrame M C ∧ θ * C = C * Jm (r₁ + 1) (s₁ + 1) ∧
      (∀ i, C i (.inl 0) = e i) ∧ (∀ i, C i (.inr 0) = f i) ∧
      ∀ a, a ≠ .inl 0 → a ≠ .inr 0 → ∃ z : Fin n₁ → ℂ, ∀ i, C i a = (ι *ᵥ z) i := by sorry
