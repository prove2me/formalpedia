-- Prove2me | Theorems.hex_b0.hex_a1.Thm_WeilConjectures_Etale_finite_H_const_of_integral_components
-- name    : WeilConjectures.Etale.finite_H_const_of_integral_components
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:38:59.880934+00:00
-- url     : https://prove2.me/theorems/b0a17441-0604-5ac7-8163-bdcf6a5616f7
-- title:
--   Finiteness for affine smooth curves reduces to integral ones
-- statement:
--   Let $k$ be algebraically closed, $X$ an affine scheme smooth of relative dimension $1$ over $k$, $A$ an abelian group and $q\in\mathbb N$. If $H^q(Z_{\mathrm{et}},A)$ is finite for every integral affine $Z$ smooth of relative dimension $1$ over $k$, then $H^q(X_{\mathrm{et}},A)$ is finite.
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

theorem WeilConjectures.Etale.finite_H_const_of_integral_components
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] (A : Ab.{1}) (q : ℕ)
    (h : ∀ (Z : Scheme.{0}) [IsIntegral Z] [IsAffine Z] (cZ : Z ⟶ Spec (CommRingCat.of k))
      [SmoothOfRelativeDimension 1 cZ], Finite ((const Z A).H q)) :
    Finite ((const X A).H q) := by sorry
