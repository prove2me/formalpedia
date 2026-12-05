-- Prove2me | Theorems.hex_b5.hex_b7.Thm_WeilConjectures_Etale_constant_zmod_iso_mu
-- name    : WeilConjectures.Etale.constant_zmod_iso_mu
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:44.142301+00:00
-- url     : https://prove2.me/theorems/b5b7af5c-7941-5d3e-9a0b-6ea3d08dd098
-- title:
--   $\mathbb Z/n\cong\mu_n$ over an algebraically closed field
-- statement:
--   Let $k$ be algebraically closed, $X$ a scheme over $k$ and $n\ge 1$ with $n\neq 0$ in $k$. The constant sheaf $\mathbb Z/n$ and the sheaf $\mu_n$ of $n$-th roots of unity on $X_{\mathrm{et}}$ are isomorphic.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §5, the case of an affine smooth curve (Kummer sequence, finiteness of $H^q(X,\mu_n)$, vanishing for $q>1$), p. 56 (PDF p. 72). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.constant_zmod_iso_mu
    {k : Type} [hk : Field k] [hclosed : IsAlgClosed k]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k))
    (n : ℕ) [hn : NeZero n] (hinv : (n : k) ≠ 0) :
    Nonempty (constZN X n ≅ mu X n) := by sorry
