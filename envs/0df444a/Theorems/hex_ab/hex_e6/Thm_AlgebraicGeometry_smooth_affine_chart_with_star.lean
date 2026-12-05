-- Prove2me | Theorems.hex_ab.hex_e6.Thm_AlgebraicGeometry_smooth_affine_chart_with_star
-- name    : AlgebraicGeometry.smooth_affine_chart_with_star
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:45.172156+00:00
-- url     : https://prove2.me/theorems/abe6988b-9611-5e8e-aa4c-3e50eb38440f
-- title:
--   A smooth scheme of dimension $d$ is locally étale over $\mathbb A^d$ and satisfies $(*)_d$
-- statement:
--   Let $K$ be a field, $f:X\to\operatorname{Spec}K$ smooth of relative dimension $d$ and $x\in X$. There are an affine open $V\ni x$ and an étale $a:V\to\mathbb A^d_K$ over $K$ such that $V\to\operatorname{Spec}K$ satisfies condition $(*)_d$ of SGA 4 XVIII 2.9 (`traceStarCondition d`).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.37.21 (tag 054L), p. 83; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_33.hex_84.Def_AlgebraicGeometry_Scheme_Hom_SmoothLocalEtaleAffineCharts

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.smooth_affine_chart_with_star
    {K : Type u} [hK : Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    [hSmooth : SmoothOfRelativeDimension d f] (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V)
      (a : Spec Γ(X, V) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) K))),
      x ∈ V ∧ Etale a ∧
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) =
        hV.fromSpec ≫ f ∧
      (hV.fromSpec ≫ f).traceStarCondition d := by sorry
