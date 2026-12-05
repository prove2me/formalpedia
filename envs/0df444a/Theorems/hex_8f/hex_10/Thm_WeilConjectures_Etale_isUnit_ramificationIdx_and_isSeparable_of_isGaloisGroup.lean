-- Prove2me | Theorems.hex_8f.hex_10.Thm_WeilConjectures_Etale_isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup
-- name    : WeilConjectures.Etale.isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:48.410514+00:00
-- url     : https://prove2.me/theorems/8f107869-6eb1-5824-bbdb-9689c596f4e2
-- title:
--   Tameness in a Galois extension of degree invertible in the base
-- statement:
--   Let $A\subseteq B$ be domains with $B$ finite and flat over $A$, $G$ a finite group acting on $B$ as a Galois group of $B/A$, with $|G|$ invertible in $A$, and $P$ a prime of $B$. Then the ramification index of $P$ over $A$ is invertible in $A$ and the residue field extension at $P$ is separable.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 112.10 (tag 0BRK) and Remark 113.6 (tag 09E8), p. 332–334. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isUnit_ramificationIdx_and_isSeparable_of_isGaloisGroup
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (hG : IsUnit ((Nat.card G : ℕ) : A))
    (P : Ideal B) [P.IsPrime]
    [Algebra (Localization.AtPrime (P.under A)) (Localization.AtPrime P)]
    [Localization.AtPrime.IsLiesOverAlgebra (P.under A) P] :
    IsUnit ((P.ramificationIdx A : ℕ) : A) ∧
      Algebra.IsSeparable (P.under A).ResidueField P.ResidueField := by sorry
