-- Prove2me | Theorems.hex_ce.hex_9b.Thm_WeilConjectures_Etale_exists_etale_local_section
-- name    : WeilConjectures.Etale.exists_etale_local_section
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:18.802234+00:00
-- url     : https://prove2.me/theorems/ce9bc679-cde5-551d-b091-3597b8d144ad
-- title:
--   Étale local sections at an isolated prime of a finite algebra
-- statement:
--   Let $A\to B$ be finite, $P$ a prime of $A$, $e$ an idempotent of $B$ such that $r$ is the only prime over $P$ not containing $e$, and $\psi:C\to\kappa(r)$ for an étale $B$-algebra $C$. There is an étale $A$-algebra $A_1$ with a prime over $P$ of the same residue field over which $\psi$ lifts to a section of $C$ after base change.
-- source:
--   Auxiliary lemma of this formalization (étale local structure, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

theorem WeilConjectures.Etale.exists_etale_local_section (P : Ideal A) [P.IsPrime] (e : B) (he : IsIdempotentElem e)
    (r : Ideal B) [r.IsPrime] [r.LiesOver P] (her : e ∉ r)
    (hr : ∀ r' : Ideal B, r'.IsPrime → r'.LiesOver P → e ∉ r' → r' = r)
    (ψ : C →ₐ[B] r.ResidueField) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (χ : A₁ →ₐ[A] P.ResidueField) (h : A₁ ⊗[A] B) (σ : C →+* Localization.Away h),
      σ.comp (algebraMap B C) = (algebraMap (A₁ ⊗[A] B) (Localization.Away h)).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom ∧
      h * (1 ⊗ₜ e) = h ∧
      ∀ 𝔮 : Ideal (A₁ ⊗[A] B), 𝔮.IsPrime →
        𝔮.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker χ.toRingHom →
        𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom = r →
        h ∉ 𝔮 := by sorry
