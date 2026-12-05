-- Prove2me | Theorems.hex_ab.hex_f0.Thm_WeilConjectures_Etale_exists_etale_split
-- name    : WeilConjectures.Etale.exists_etale_split
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:26.376313+00:00
-- url     : https://prove2.me/theorems/abf0f209-3464-5975-9102-ae1fcd54f0ef
-- title:
--   Étale local splitting of a finite algebra at a prime
-- statement:
--   Let $A\to B$ be finite, $P$ a prime of $A$, and for each prime $q$ of $B$ over $P$ an étale $B$-algebra $C_q$ with a $B$-map $C_q\to\kappa(q)$. There is an étale $A$-algebra $A'$ with a prime over $P$ of the same residue field such that $A'\otimes_AB$ decomposes accordingly.
-- source:
--   EGA IV₄, §18; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem WeilConjectures.Etale.exists_etale_split (P : Ideal A) [P.IsPrime]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)]
    (ψ : ∀ (q : Ideal B) [q.IsPrime] [q.LiesOver P], C q →ₐ[B] q.ResidueField) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (χ : A' →ₐ[A] P.ResidueField) (a : A') (_ : χ a ≠ 0) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      algebraMap A' (A' ⊗[A] B) a ∈ Ideal.span (Set.range h) ∧ (∀ i, (q i).LiesOver P) := by sorry
