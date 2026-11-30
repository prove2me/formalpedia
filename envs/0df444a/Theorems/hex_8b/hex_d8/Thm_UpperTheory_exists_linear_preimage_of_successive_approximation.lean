-- Prove2me | Theorems.hex_8b.hex_d8.Thm_UpperTheory_exists_linear_preimage_of_successive_approximation
-- name    : UpperTheory.exists_linear_preimage_of_successive_approximation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:40:39.83493+00:00
-- url     : https://prove2.me/theorems/8bd8bcb3-6ab0-4bc1-976b-fd601e04d9b6
-- title:
--   Upper Theory: exists linear preimage of successive approximation
-- statement:
--   The Upper Theory construction uses the exists linear preimage of successive approximation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsLinearPreimageOfSuccessiveApproximation.lean#L3-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsLinearPreimageOfSuccessiveApproximation.lean#L3-L69

import Mathlib
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_linear_preimage_of_successive_approximation :
    ∀ (A M ι : Type) [CommRing A] [AddCommGroup M] [Module A M] [Fintype ι] (I : Ideal A) [IsAdicComplete I A] (V : ℕ → Submodule A M) (σ : (ι → A) →ₗ[A] M), Antitone V → (∀ k, (I ^ k • ⊤ : Submodule A M) ≤ V k) → (∀ f, (∀ k, f ∈ V k) → f = 0) → (∀ j, ∀ f ∈ V j, ∃ a : ι → A, (∀ i, a i ∈ I ^ j) ∧ f - σ a ∈ V (j + 1)) → ∀ j, ∀ f ∈ V j, ∃ a : ι → A, (∀ i, a i ∈ I ^ j) ∧ σ a = f := by sorry
