-- Prove2me | Theorems.hex_88.hex_58.Thm_WeilConjectures_Etale_Frobenius_geomFrob_finite_flat_rank
-- name    : WeilConjectures.Etale.Frobenius.geomFrob_finite_flat_rank
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:06:07.161628+00:00
-- url     : https://prove2.me/theorems/8858062a-74b0-5836-ad31-07753bd0547d
-- title:
--   The base-changed finite-field Frobenius is finite flat of degree q^n
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $q=|k|$, and $f:Y\to\operatorname{Spec}k$ smooth of relative dimension $n$ and geometrically irreducible. Let $F:Y_{\bar k}\to Y_{\bar k}$ be the base change, to $Y_{\bar k}=Y\times_{\operatorname{Spec}k}\operatorname{Spec}\bar k$ for an algebraic closure $\bar k$, of the $q$-power Frobenius endomorphism of $Y$ over $k$. Then $F$ is finite and flat, and its rank at every point of $Y_{\bar k}$ is $q^n$.
-- source:
--   The Stacks Project, Varieties, Lemmas 33.36.10 and 33.36.11 (Tags 0CCF, 0CCG); J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), 27.1. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c9.hex_de.Def_WeilConjectures_Etale_FrobeniusRelative

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Schemes

theorem WeilConjectures.Etale.Frobenius.geomFrob_finite_flat_rank (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f]
    [GeometricallyIrreducible f] :
    IsFinite (geomFrob p f) ∧ Flat (geomFrob p f) ∧
      ∀ x : geom f, (geomFrob p f).finrank x = Nat.card k ^ n := by sorry
