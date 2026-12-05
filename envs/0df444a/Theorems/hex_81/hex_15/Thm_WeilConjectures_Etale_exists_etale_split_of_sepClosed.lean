-- Prove2me | Theorems.hex_81.hex_15.Thm_WeilConjectures_Etale_exists_etale_split_of_sepClosed
-- name    : WeilConjectures.Etale.exists_etale_split_of_sepClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:44:49.863153+00:00
-- url     : https://prove2.me/theorems/81155a07-011d-5a67-b534-940cb49409f9
-- title:
--   Étale local splitting of a finite algebra at a separably closed point
-- statement:
--   The splitting of `exists_etale_split` at a point $A\to\Omega$ with $\Omega$ separably closed, with the given primes $Q_q$ of the $C_q$.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct Polynomial
universe u v
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.exists_etale_split_of_sepClosed {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (a : A') (_ : φ a ≠ 0) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      algebraMap A' (A' ⊗[A] B) a ∈ Ideal.span (Set.range h) ∧
      (∀ i, (q i).comap (algebraMap A B) = RingHom.ker (algebraMap A Ω)) := by sorry
