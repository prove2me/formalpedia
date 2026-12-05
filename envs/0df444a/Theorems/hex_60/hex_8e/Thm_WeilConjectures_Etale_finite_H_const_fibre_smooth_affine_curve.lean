-- Prove2me | Theorems.hex_60.hex_8e.Thm_WeilConjectures_Etale_finite_H_const_fibre_smooth_affine_curve
-- name    : WeilConjectures.Etale.finite_H_const_fibre_smooth_affine_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:58.177296+00:00
-- url     : https://prove2.me/theorems/608e05d4-90cc-5a5b-999d-07e6b888f8e0
-- title:
--   Finiteness of étale cohomology of an affine smooth curve over a separably closed field
-- statement:
--   Let $K$ be separably closed, $X$ an affine scheme smooth of relative dimension $1$ over $K$, and $G$ a finite abelian group whose order is invertible in $K$. Then $H^q(X_{\mathrm{et}},G)$ is finite for every $q$ (constant coefficients $G$).
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.finite_H_const_fibre_smooth_affine_curve
    {K : Type} [Field K] [IsSepClosed K] {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 c]
    (G : Type) [AddCommGroup G] [Finite G] (hOrder : (Nat.card G : K) ≠ 0) (q : ℕ) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by sorry
