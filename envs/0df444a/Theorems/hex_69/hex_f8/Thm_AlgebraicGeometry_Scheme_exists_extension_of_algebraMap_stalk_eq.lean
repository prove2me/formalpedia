-- Prove2me | Theorems.hex_69.hex_f8.Thm_AlgebraicGeometry_Scheme_exists_extension_of_algebraMap_stalk_eq
-- name    : AlgebraicGeometry.Scheme.exists_extension_of_algebraMap_stalk_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:20.369836+00:00
-- url     : https://prove2.me/theorems/69f88cc2-be9b-5a8d-bea8-6baa8e28143c
-- title:
--   A section regular at a set of points extends to an open containing them
-- statement:
--   Let $X$ be an integral scheme, $U\subseteq X$ a nonempty open, $f\in\Gamma(U,\mathcal O_X)$ and $S\subseteq X$ a set of points such that, for each $x\in S$, the image of $f$ in the function field comes from $\mathcal O_{X,x}$. Then there are an open $W\supseteq U$ containing $S$ and $s\in\Gamma(W,\mathcal O_X)$ restricting to $f$ on $U$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.1 (tag 04L4) and its proof, p. 51–52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open AlgebraicGeometry.Scheme
set_option autoImplicit false
universe u
open AlgebraicGeometry TopologicalSpace Order CategoryTheory Opposite

theorem AlgebraicGeometry.Scheme.exists_extension_of_algebraMap_stalk_eq
    (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] (f : Γ(X, U)) (S : Set X)
    (hS : ∀ x ∈ S, ∃ g : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField g = X.germToFunctionField U f) :
    ∃ (W : X.Opens) (hUW : U ≤ W) (s : Γ(X, W)),
      (∀ x ∈ S, x ∈ W) ∧ X.presheaf.map (homOfLE hUW).op s = f := by sorry
