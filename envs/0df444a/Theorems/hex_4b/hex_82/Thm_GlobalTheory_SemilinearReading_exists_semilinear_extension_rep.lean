-- Prove2me | Theorems.hex_4b.hex_82.Thm_GlobalTheory_SemilinearReading_exists_semilinear_extension_rep
-- name    : GlobalTheory.SemilinearReading.exists_semilinear_extension_rep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:22:26.384134+00:00
-- url     : https://prove2.me/theorems/4b82a887-9817-57e1-935f-3d69f1d480ff
-- title:
--   Semilinear Reading: exists semilinear extension rep
-- statement:
--   The Semilinear Reading construction uses the exists semilinear extension rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearExtensionOfFormWithTransportedRe.lean#L7-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearExtensionOfFormWithTransportedRe.lean#L7-L75

import Mathlib
import Definitions.hex_b4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearExtensionOfFormWithTransportedRe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.SemilinearReading

theorem GlobalTheory.SemilinearReading.exists_semilinear_extension_rep :
    ∀ {K LL Cs W G : Type} [Field K] [Field LL] [Algebra K LL] [AddCommGroup Cs] [Module K Cs] [AddCommGroup W] [Module ℂ W] [Group G] {n m : ℕ} (σ₀ : K →+* ℂ) (σ : LL →+* ℂ), (∀ a, σ (algebraMap K LL a) = σ₀ a) → ∀ (cu : Cs →ₗ[K] (Fin n → LL)) (b : Fin m → Cs), Submodule.span K (Set.range b) = ⊤ → LinearIndependent LL (fun k => cu (b k)) → Submodule.span LL (Set.range fun k => cu (b k)) = ⊤ → ∀ (R : Cs →ₛₗ[σ₀] W), LinearIndependent ℂ (fun k => R (b k)) → Submodule.span ℂ (Set.range R) = ⊤ → ∀ (ρL : G →* ((Fin n → LL) →ₗ[LL] (Fin n → LL))), ∃ (f : (Fin n → LL) →ₛₗ[σ] W) (ρ : Representation ℂ G W), (∀ F, f (cu F) = R F) ∧ (∀ g w, ρ g (f w) = f (ρL g w)) ∧ (LinearIndependent ℂ fun k => f (Pi.single k 1)) ∧ Submodule.span ℂ (Set.range f) = ⊤ := by sorry
