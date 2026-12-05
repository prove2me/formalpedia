-- Prove2me | Theorems.hex_7c.hex_4b.Thm_WeilConjectures_Etale_finite_H_mu_affine_curve
-- name    : WeilConjectures.Etale.finite_H_mu_affine_curve
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:59.972504+00:00
-- url     : https://prove2.me/theorems/7c4b4fa6-ced3-5bce-9d7b-40d5b19c6e6b
-- title:
--   $H^q(X,\mu_n)$ is finite for an affine smooth curve
-- statement:
--   Let $k$ be an algebraically closed field and $X$ an integral affine scheme, smooth of relative dimension $1$ over $k$ (an affine smooth connected curve), and $n\ge 1$ with $n\neq 0$ in $k$. Then $H^q(X_{\mathrm{et}},\mu_n)$ is finite for every $q$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.finite_H_mu_affine_curve
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (q : ℕ) :
    Finite ((mu X n).H q) := by sorry
