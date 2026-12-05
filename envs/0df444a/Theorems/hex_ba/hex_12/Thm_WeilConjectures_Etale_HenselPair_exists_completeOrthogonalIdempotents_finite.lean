-- Prove2me | Theorems.hex_ba.hex_12.Thm_WeilConjectures_Etale_HenselPair_exists_completeOrthogonalIdempotents_finite
-- name    : WeilConjectures.Etale.HenselPair.exists_completeOrthogonalIdempotents_finite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:24.756483+00:00
-- url     : https://prove2.me/theorems/ba12f8bd-59af-5945-b604-7d6d6ea708eb
-- title:
--   A finite algebra over a henselian local ring splits into local factors by idempotents
-- statement:
--   Let $A$ be a henselian local ring and $C$ a finite $A$-algebra. There is a complete family of orthogonal idempotents $\varepsilon_1,\dots,\varepsilon_n$ of $C$ such that each $\varepsilon_i$ lies outside at most one maximal ideal of $C$.
-- source:
--   Standard (finite algebras over henselian local rings); Stacks Project, Tag 04GG, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial IsLocalRing TensorProduct
universe u v

theorem WeilConjectures.Etale.HenselPair.exists_completeOrthogonalIdempotents_finite {A : Type u} [CommRing A]
    [HenselianLocalRing A] (C : Type v) [CommRing C] [Algebra A C] [Module.Finite A C] :
    ∃ (n : ℕ) (ε : Fin n → C), CompleteOrthogonalIdempotents ε ∧
      ∀ i (M₁ M₂ : Ideal C), M₁.IsMaximal → M₂.IsMaximal → ε i ∉ M₁ → ε i ∉ M₂ → M₁ = M₂ := by sorry
