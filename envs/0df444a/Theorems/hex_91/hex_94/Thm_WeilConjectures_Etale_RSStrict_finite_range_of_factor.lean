-- Prove2me | Theorems.hex_91.hex_94.Thm_WeilConjectures_Etale_RSStrict_finite_range_of_factor
-- name    : WeilConjectures.Etale.RSStrict.finite_range_of_factor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:17.954969+00:00
-- url     : https://prove2.me/theorems/91948c4d-a52b-5b3b-b6c9-a6b8086e01c5
-- title:
--   The image of a factor bounds the image of the composite
-- statement:
--   Let $f=g\circ h$ be homomorphisms of abelian groups ($h:A\to B$, $g:B\to C$) and $n\in\mathbb N$. If the image of $g$ is finite with at most $n$ elements, so is the image of $f$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

theorem WeilConjectures.Etale.RSStrict.finite_range_of_factor {A B C : Ab.{1}} (f : A ⟶ C) (g : B ⟶ C)
    (h : A ⟶ B) (w : h ≫ g = f) (n : ℕ)
    (H : Finite (Set.range g) ∧ Nat.card (Set.range g) ≤ n) :
    Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ n := by sorry
