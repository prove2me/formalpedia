-- Prove2me | Theorems.hex_58.hex_e5.Thm_MvPolynomial_exists_le_of_irreducible_map_fibre
-- name    : MvPolynomial.exists_le_of_irreducible_map_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:20.584499+00:00
-- url     : https://prove2.me/theorems/58e51007-3df2-5b97-84c0-3a1f9c732fcf
-- title:
--   Fibres of a hypersurface with absolutely irreducible equation
-- statement:
--   Let $A$ be a domain, $P\in A[\sigma]$, $I$ an ideal of $A[\sigma]$ with $P\in I$ and $aI\subseteq(P)$, and $c\in A$ such that the image of $P$ is irreducible over every field $E$ with $A\to E$ not killing $c$. For every prime $\mathfrak p\not\ni ac$ of $A$, the primes of $A[\sigma]$ containing $I$ and lying over $\mathfrak p$ have a smallest element.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 27.5 (tag 0559), proof, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem MvPolynomial.exists_le_of_irreducible_map_fibre
    {A : Type} [CommRing A] [IsDomain A] {σ : Type} (P : MvPolynomial σ A)
    (I : Ideal (MvPolynomial σ A)) (a c : A)
    (hsat : ∀ Q ∈ I, MvPolynomial.C a * Q ∈ Ideal.span {P}) (hPI : P ∈ I)
    (hc : ∀ (E : Type) [Field E] (φ : A →+* E), φ c ≠ 0 → Irreducible (MvPolynomial.map φ P))
    (p : PrimeSpectrum A) (hp : a * c ∉ p.asIdeal) :
    ∃ 𝔮 : PrimeSpectrum (MvPolynomial σ A), I ≤ 𝔮.asIdeal ∧
      PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial σ A) 𝔮 = p ∧
      ∀ Q : PrimeSpectrum (MvPolynomial σ A), I ≤ Q.asIdeal →
        PrimeSpectrum.comap (MvPolynomial.C : A →+* MvPolynomial σ A) Q = p → 𝔮 ≤ Q := by sorry
