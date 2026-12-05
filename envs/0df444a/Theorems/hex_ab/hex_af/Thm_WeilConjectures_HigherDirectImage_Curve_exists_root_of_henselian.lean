-- Prove2me | Theorems.hex_ab.hex_af.Thm_WeilConjectures_HigherDirectImage_Curve_exists_root_of_henselian
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_root_of_henselian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:39.369662+00:00
-- url     : https://prove2.me/theorems/abafc972-0ff7-59fe-8e09-171e22b967fe
-- title:
--   Primitive roots of unity in a strictly henselian local ring
-- statement:
--   If $R$ is henselian local with separably closed residue field and $N$ is invertible in $R$, there is $\zeta\in R$ with $\zeta^N=1$ and $\zeta^k-1$ a unit for $0<k<N$.
-- source:
--   Standard (Hensel's lemma applied to $X^N-1$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))
variable (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

theorem WeilConjectures.HigherDirectImage.Curve.exists_root_of_henselian {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] (N : ℕ) [NeZero N] (hN : IsUnit (N : R)) :
    ∃ ζ : R, ζ ^ N = 1 ∧ ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1) := by sorry
