-- Prove2me | Theorems.hex_4c.hex_d5.Thm_POLY_MvPolynomial_irreducible_map_of_kronecker
-- name    : POLY.MvPolynomial.irreducible_map_of_kronecker
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:19:59.40203+00:00
-- url     : https://prove2.me/theorems/4cd518f9-2330-5e37-8997-e69cb2f3dd36
-- title:
--   Pointwise irreducibility from Kronecker factors
-- statement:
--   Let R be a unique factorization domain and K a field, with coefficient map ψ:R→K. Let F be a positive-total-degree multivariate polynomial. Assume the weighted exponent map is injective on a set T containing all exponents of degree at most deg F, ψ preserves the nonzero leading coefficient of its Kronecker substitution, and the mapped positive-degree factors are irreducible. For every submultiset of these factors assume that one inverse-substitution factor is constant, or the specialized F is not any scalar multiple of the specialized product of the two inverse factors. Then map ψ F is irreducible.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertKronecker.lean#L249-L322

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
import Theorems.hex_b5.hex_6f.Thm_POLY_MvPolynomial_associated_map_kronecker_prod
import Theorems.hex_4e.hex_ff.Thm_POLY_exists_le_associated_of_mul_associated_prod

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





omit [IsDomain R] in
/-- **Kronecker's reduction, pointwise.** Let `F` have positive total degree, `weight e`
injective on a set `T` of exponents containing those of degree at most that of `F`, and
`ψ : R →+* K`. Suppose that `ψ` keeps the leading coefficient of the Kronecker substitution
`G` of `F`, that the images of the irreducible factors of positive degree of `G` are
irreducible, and that for every subproduct `P` of these factors with complementary subproduct
`Q`, either `kroneckerInv P` or `kroneckerInv Q` is constant or the image of `F` is not a
multiple of the image of `kroneckerInv P * kroneckerInv Q`. Then the image of `F` is
irreducible. -/
theorem irreducible_map_of_kronecker [DecidableEq R] (ψ : R →+* K) {F : MvPolynomial (Fin s) R}
    (hF0 : 0 < F.totalDegree) {T : Finset (Fin s →₀ ℕ)} {e : Fin s → ℕ}
    (he : Set.InjOn (weight e) (T : Set (Fin s →₀ ℕ)))
    (hT : ∀ d : Fin s →₀ ℕ, (d.sum fun _ n ↦ n) ≤ F.totalDegree → d ∈ T)
    (hlc : ψ (kronecker e F).leadingCoeff ≠ 0)
    (hirr : ∀ g ∈ kroneckerFactors e F, Irreducible (g.map ψ))
    (hprop : ∀ I ≤ kroneckerFactors e F,
      ((kroneckerInv T e I.prod).totalDegree = 0 ∨
        (kroneckerInv T e (kroneckerFactors e F - I).prod).totalDegree = 0) ∨
      ∀ κ : K, map ψ F ≠ C κ * map ψ
        (kroneckerInv T e I.prod * kroneckerInv T e (kroneckerFactors e F - I).prod)) :
    Irreducible (map ψ F) := by sorry



end Reduction

end MvPolynomial

end POLY
