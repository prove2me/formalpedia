-- Prove2me | Theorems.hex_d1.hex_db.Thm_WeilConjectures_Etale_finite_h0_constant_zmod
-- name    : WeilConjectures.Etale.finite_h0_constant_zmod
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:38.513585+00:00
-- url     : https://prove2.me/theorems/d1dbaf14-9fd5-5b0f-bf4c-6c29fa8c676d
-- title:
--   $H^0(X,\mathbb Z/n)$ is finite for connected $X$
-- statement:
--   Let $X$ be a connected scheme and $n\ge 1$. Then $H^0(X_{\mathrm{et}},\mathbb Z/n)$ is finite.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.finite_h0_constant_zmod
    (X : Scheme.{0}) [hconnected : ConnectedSpace X]
    (n : ℕ) [hn : NeZero n] :
    Finite ((constZN X n).H 0) := by sorry
