-- Prove2me | Theorems.hex_c7.hex_40.Thm_WeilConjectures_Etale_finite_H_const_smooth_affine_curve_of_isAlgClosed
-- name    : WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isAlgClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:58.138046+00:00
-- url     : https://prove2.me/theorems/c740e040-fc10-5285-9342-6f1e25394c64
-- title:
--   Finiteness of étale cohomology of an affine smooth curve over an algebraically closed field
-- statement:
--   Let $k$ be algebraically closed, $X$ an affine scheme smooth of relative dimension $1$ over $k$, and $G$ a finite abelian group whose order is invertible in $k$. Then $H^q(X_{\mathrm{et}},G)$ is finite for every $q$.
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

theorem WeilConjectures.Etale.finite_H_const_smooth_affine_curve_of_isAlgClosed
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (G : Type) [AddCommGroup G] [Finite G] (hOrder : (Nat.card G : k) ≠ 0) (q : ℕ) :
    Finite ((const X (AddCommGrpCat.of (ULift.{1} G))).H q) := by sorry
