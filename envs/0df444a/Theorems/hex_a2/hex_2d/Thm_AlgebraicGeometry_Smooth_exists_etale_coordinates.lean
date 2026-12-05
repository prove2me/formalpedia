-- Prove2me | Theorems.hex_a2.hex_2d.Thm_AlgebraicGeometry_Smooth_exists_etale_coordinates
-- name    : AlgebraicGeometry.Smooth.exists_etale_coordinates
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:23.477283+00:00
-- url     : https://prove2.me/theorems/a22d53dd-8f40-51e8-b862-876cd2b54d9a
-- title:
--   Étale coordinates for a smooth morphism
-- statement:
--   Let $f:X\to S$ be smooth and $x\in X$. There are affine opens $S_0\ni f(x)$ and $W\ni x$ with $f(W)\subseteq S_0$, $d\in\mathbb N$ and $t_1,\dots,t_d\in\Gamma(W,\mathcal O_X)$ such that $\Gamma(S_0)[x_1,\dots,x_d]\to\Gamma(W)$, $x_i\mapsto t_i$, is étale.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 37.21 (tag 054L), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Smooth.exists_etale_coordinates {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (x : X) :
    ∃ (S₀ : S.Opens) (_ : IsAffineOpen S₀) (W : X.Opens) (_ : IsAffineOpen W) (_ : x ∈ W)
      (e : W ≤ f ⁻¹ᵁ S₀) (d : ℕ) (t : Fin d → Γ(X, W)),
      (MvPolynomial.eval₂Hom (f.appLE S₀ W e).hom t).Etale := by sorry
