-- Prove2me | Theorems.hex_64.hex_e4.Thm_POLY_Polynomial_not_isRoot_map_of_map_eq_subsetProdResolvent
-- name    : POLY.Polynomial.not_isRoot_map_of_map_eq_subsetProdResolvent
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:06:28.986348+00:00
-- url     : https://prove2.me/theorems/64e4c082-4e6b-5cb6-920b-bb4c5c47401a
-- title:
--   A subset-product resolvent has no base-field root
-- statement:
--   For the monic F over A, irreducible over its fraction field K and split over the finite Galois extension E, assume the submultiset products at c distinguish all submultisets of its roots. If R over A maps to the subset-product resolvent over E, no z in K is a root of the image of R.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertResolvent.lean#L157-L202

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent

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





/-- If `F` is monic, irreducible over `K` and split in the Galois extension `E`, and the products
`∏_{a ∈ S} (c - a)` over sub-multisets of its roots are pairwise distinct, then a polynomial `R`
over `A` mapping to the subset-product resolvent of the roots has no root in `K`. -/
theorem not_isRoot_map_of_map_eq_subsetProdResolvent {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A K))) (hsplit : (F.map (algebraMap A E)).Splits)
    {c : ℕ} (hc : ∀ S ∈ (F.map (algebraMap A E)).roots.powerset,
      ∀ S' ∈ (F.map (algebraMap A E)).roots.powerset,
        (S.map ((c : E) - ·)).prod = (S'.map ((c : E) - ·)).prod → S = S')
    {R : A[X]} (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots) (z : K) :
    ¬ (R.map (algebraMap A K)).IsRoot z := by sorry

end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral











end POLY.Polynomial
