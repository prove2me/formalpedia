-- Prove2me | Theorems.hex_af.hex_b4.Thm_GlobalTheory_CMNorm_associated_det_mul_conj
-- name    : GlobalTheory.CMNorm.associated_det_mul_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:53:47.87885+00:00
-- url     : https://prove2.me/theorems/afb4b4b0-eb3e-447d-88c7-82aa7b088230
-- title:
--   CMNorm: associated det mul conj
-- statement:
--   The CMNorm construction uses the associated det mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L184-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L184-L250

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix

theorem GlobalTheory.CMNorm.associated_det_mul_conj : ∀ (A R Λ : Type) [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R] (ι : Λ →+* R),
    Submodule.span A (Set.range ι) = ⊤ → ∀ (c : Λ →+* Λ) (cR : R →ₐ[A] R), (∀ a, cR (ι a) = ι (c a)) →
    (∀ a, c (c a) = a) →
    ∀ (T₁ T₂ T : Type) [AddCommGroup T₁] [Module A T₁] [AddCommGroup T₂] [Module A T₂] [AddCommGroup T] [Module A T]
      (ρ₁ : Λ →+* Module.End A T₁) (ρ₂ : Λ →+* Module.End A T₂) (ρ : Λ →+* Module.End A T)
      (e₁ : LinearMap.BilinForm A T₁) (e₂ : LinearMap.BilinForm A T₂) (e : LinearMap.BilinForm A T),
      Function.Bijective e₁ → Function.Bijective e₂ → Function.Bijective e →
      (∀ a x y, e₁ (ρ₁ a x) y = e₁ x (ρ₁ (c a) y)) → (∀ a x y, e₂ (ρ₂ a x) y = e₂ x (ρ₂ (c a) y)) →
      (∀ a x y, e (ρ a x) y = e x (ρ (c a) y)) →
    ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (φ₁ : m → (T₁ →ₗ[A] T)) (φ₂ : n → (T₂ →ₗ[A] T)) (g₁ : Matrix m m Λ) (g₂ : Matrix n n Λ),
      (∀ k a x, φ₁ k (ρ₁ a x) = ρ a (φ₁ k x)) → (∀ k a x, φ₂ k (ρ₂ a x) = ρ a (φ₂ k x)) →
      (∀ k l x y, e (φ₁ k x) (φ₁ l y) = e₁ (ρ₁ (g₁ k l) x) y) →
      (∀ k l x y, e (φ₂ k x) (φ₂ l y) = e₂ (ρ₂ (g₂ k l) x) y) →
      (∀ k l x y, e (φ₁ k x) (φ₂ l y) = 0) → (∀ k l x y, e (φ₂ k x) (φ₁ l y) = 0) →
    ∀ (f₁ : (Unit → R) ≃ₗ[A] T₁) (f₂ : (Unit → R) ≃ₗ[A] T₂) (f : (m ⊕ n → R) ≃ₗ[A] T),
      (∀ a r, f₁ (ι a • r) = ρ₁ a (f₁ r)) → (∀ a r, f₂ (ι a • r) = ρ₂ a (f₂ r)) →
      (∀ a r, f (ι a • r) = ρ a (f r)) →
    ∀ M : Matrix (m ⊕ n) (m ⊕ n) R, (∀ k, f (M (Sum.inl k)) = φ₁ k (f₁ 1)) →
      (∀ k, f (M (Sum.inr k)) = φ₂ k (f₂ 1)) →
      Associated (M.det * cR M.det) (ι (g₁.det * g₂.det)) := by sorry
