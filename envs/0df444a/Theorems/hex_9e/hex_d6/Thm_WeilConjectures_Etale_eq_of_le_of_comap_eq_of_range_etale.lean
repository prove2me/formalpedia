-- Prove2me | Theorems.hex_9e.hex_d6.Thm_WeilConjectures_Etale_eq_of_le_of_comap_eq_of_range_etale
-- name    : WeilConjectures.Etale.eq_of_le_of_comap_eq_of_range_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:45.577845+00:00
-- url     : https://prove2.me/theorems/9ed63438-7ff6-5f18-8d8e-b2e1b96e4a4e
-- title:
--   Incomparability for unions of images of étale algebras
-- statement:
--   Let $S$ be an $R$-algebra in which every element lies in the image of an étale $R$-algebra. If $Q_1\subseteq Q_2$ are primes of $S$ with the same contraction to $R$, then $Q_1=Q_2$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 46.12 (tag 0AH1), p. 116. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.5 (tag 00UW), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.eq_of_le_of_comap_eq_of_range_etale {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S]
    (hS : ∀ s : S, ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (φ : B →ₐ[R] S), s ∈ φ.range)
    (Q₁ Q₂ : Ideal S) [Q₁.IsPrime] [Q₂.IsPrime] (hle : Q₁ ≤ Q₂)
    (hc : Q₁.comap (algebraMap R S) = Q₂.comap (algebraMap R S)) : Q₁ = Q₂ := by sorry
