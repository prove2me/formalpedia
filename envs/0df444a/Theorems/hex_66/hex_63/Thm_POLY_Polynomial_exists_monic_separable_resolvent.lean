-- Prove2me | Theorems.hex_66.hex_63.Thm_POLY_Polynomial_exists_monic_separable_resolvent
-- name    : POLY.Polynomial.exists_monic_separable_resolvent
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:39:55.280243+00:00
-- url     : https://prove2.me/theorems/66632b6d-9dd9-5e37-9cf3-813c703cf7e7
-- title:
--   A monic separable resolvent for an irreducible polynomial
-- statement:
--   Let A be an integrally closed domain of characteristic zero and F∈A[X] monic, irreducible over its fraction field. There exists monic R∈A[X], separable and root-free over the fraction field, such that for any map A→L to a field, root-freeness of the specialized R implies irreducibility of the specialized F.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertResolvent.lean#L378-L412

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Theorems.hex_de.hex_a7.Thm_POLY_Polynomial_exists_monic_map_eq_subsetProdResolvent
import Theorems.hex_03.hex_3c.Thm_POLY_Polynomial_exists_natCast_injOn_prod_sub
import Theorems.hex_3e.hex_a0.Thm_POLY_Polynomial_irreducible_map_of_forall_not_isRoot
import Theorems.hex_64.hex_e4.Thm_POLY_Polynomial_not_isRoot_map_of_map_eq_subsetProdResolvent
import Theorems.hex_81.hex_d3.Thm_POLY_Polynomial_separable_subsetProdResolvent

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]















section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral





/-- **The resolvent reduction, with separability.** Let `A` be an integrally closed domain of
characteristic zero and `F ∈ A[x]` monic and irreducible over the fraction field of `A`. There is
a monic `R ∈ A[y]`, separable and without a root over the fraction field, such that, for every
ring homomorphism `φ` from `A` to a field `L`, the specialization of `F` under `φ` is irreducible
whenever the specialization of `R` has no root in `L`. Schinzel, Section 1.9, Lemma 2, p. 77, in
the form used on p. 300. -/
theorem exists_monic_separable_resolvent {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A (FractionRing A)))) :
    ∃ R : A[X], R.Monic ∧ (R.map (algebraMap A (FractionRing A))).Separable ∧
      (∀ z : FractionRing A, ¬ (R.map (algebraMap A (FractionRing A))).IsRoot z) ∧
      ∀ (L : Type v) [Field L] (φ : A →+* L), (∀ z : L, ¬ (R.map φ).IsRoot z) →
        Irreducible (F.map φ) := by sorry





end POLY.Polynomial
