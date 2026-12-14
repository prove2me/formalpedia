-- Prove2me | Theorems.hex_a7.hex_89.Thm_POLY_MvPolynomial_holdsOnSubprogressions_irreducible_map
-- name    : POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:39:43.460944+00:00
-- url     : https://prove2.me/theorems/a7894442-6219-5e95-b41f-5b2bed82c1b4
-- title:
--   Preserving multivariate irreducibility on subprogressions
-- statement:
--   Let a family of coefficient maps from a unique factorization domain R to a field K be indexed by integral r-tuples. Suppose nonzero scalars stay nonzero on subprogressions, and each irreducible positive-degree univariate polynomial remains irreducible on subprogressions. Then every irreducible positive-total-degree multivariate polynomial remains irreducible on subprogressions.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertKronecker.lean#L324-L370

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
import Theorems.hex_00.hex_7f.Thm_Finsupp_exists_injOn_weight
import Theorems.hex_4c.hex_d5.Thm_POLY_MvPolynomial_irreducible_map_of_kronecker
import Theorems.hex_5d.hex_1b.Thm_POLY_MvPolynomial_totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Kronecker's reduction for Hilbert's irreducibility theorem

The Kronecker substitution `x_k ↦ X ^ e_k` reduces irreducibility questions for polynomials in
several variables `x₁, …, x_s` to one variable. If `F` is irreducible over a factorial domain
`R` and its specialization `F_t` under a ring homomorphism `R →+* K` to a field factors as
`a * b`, then the Kronecker substitution of `a` is, up to a constant, the specialization of a
subproduct `P` of the irreducible factors of the Kronecker substitution `G` of `F`, provided those
factors stay irreducible. Inverting the substitution, `F_t` is then a multiple of the
specialization of `kroneckerInv P * kroneckerInv Q`, with `Q` the complementary subproduct; this
excludes `t` outside the zero set of a nonzero coefficient minor unless `F` itself is
proportional to `kroneckerInv P * kroneckerInv Q`, which by irreducibility forces one factor to be
constant. Hence Hilbert's irreducibility theorem in one variable `x`, together with the
nonvanishing of nonzero parameter polynomials, implies the theorem in several variables.

## Main definitions

* `POLY.MvPolynomial.kronecker e`: the Kronecker substitution `x_k ↦ X ^ e_k`.
* `POLY.MvPolynomial.kroneckerInv T e`: its left inverse on polynomials supported in `T`.
* `POLY.MvPolynomial.kroneckerFactors e F`: the irreducible factors of positive degree of the
  Kronecker substitution of `F`.

## Main results

* `POLY.exists_le_associated_of_mul_associated_prod`: splitting a product of primes between two
  factors.
* `POLY.MvPolynomial.irreducible_map_of_kronecker`: the pointwise reduction.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`: the reduction for properties
  holding on subprogressions.

## Implementation notes

The separating weight `e` is provided by TauCeti (`Finsupp.exists_injOn_weight`), and the
inversion of the substitution on separated supports by TauCeti's
`MvPolynomial.coeff_aeval_X_pow_weight`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4, proof of Theorem 46 (the reduction to one variable by Kronecker's
  substitution).
-/


namespace POLY



namespace MvPolynomial

open _root_.MvPolynomial Finsupp

section Kronecker

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

















end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}







/-- **Kronecker's reduction** of Hilbert's irreducibility theorem from several variables to one.
Let `φ t : R →+* K` be ring homomorphisms indexed by `t ∈ ℤ^r`. Suppose that every nonzero
`c ∈ R` has `φ t c ≠ 0` on subprogressions of every progression, and that every irreducible
`g ∈ R[X]` of positive degree has irreducible image under `φ t` on subprogressions of every
progression. Then the same holds for every irreducible `F ∈ R[x₁, …, x_s]` of positive total
degree. -/
theorem holdsOnSubprogressions_irreducible_map {r : ℕ} (φ : (Fin r → ℤ) → R →+* K)
    (h₀ : ∀ c : R, c ≠ 0 → HoldsOnSubprogressions fun t ↦ φ t c ≠ 0)
    (h₁ : ∀ g : Polynomial R, Irreducible g → 0 < g.natDegree →
      HoldsOnSubprogressions fun t ↦ Irreducible (g.map (φ t)))
    {F : MvPolynomial (Fin s) R} (hF : Irreducible F) (hF0 : 0 < F.totalDegree) :
    HoldsOnSubprogressions fun t ↦ Irreducible (map (φ t) F) := by sorry

end Reduction

end MvPolynomial

end POLY
