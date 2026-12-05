-- Prove2me | Theorems.hex_7a.hex_27.Thm_WeilConjectures_Etale_exists_etale_split_unit
-- name    : WeilConjectures.Etale.exists_etale_split_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:44:51.066766+00:00
-- url     : https://prove2.me/theorems/7a273c1e-c815-51ca-992b-67315c6730d7
-- title:
--   Étale local splitting with a separating unit
-- statement:
--   Variant of `exists_etale_split_of_sepClosed` producing in addition the unit separating the factors of the decomposition.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct Polynomial
universe u v
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem WeilConjectures.Etale.exists_etale_split_unit {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (_ : A' →ₐ[A] Ω) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      Ideal.span (Set.range h) = ⊤ ∧
      (∀ i, (q i).comap (algebraMap A B) = RingHom.ker (algebraMap A Ω)) := by sorry
