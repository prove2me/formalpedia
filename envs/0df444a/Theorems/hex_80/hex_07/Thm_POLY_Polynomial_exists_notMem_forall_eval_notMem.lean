-- Prove2me | Theorems.hex_80.hex_07.Thm_POLY_Polynomial_exists_notMem_forall_eval_notMem
-- name    : POLY.Polynomial.exists_notMem_forall_eval_notMem
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:20:53.36456+00:00
-- url     : https://prove2.me/theorems/8007a4bd-f20e-5855-9bcb-6030adaea611
-- title:
--   A root-free prime for an irreducible monic polynomial
-- statement:
--   Assume the packaged Chebotarev density inputs for a number field K. Let f∈O_K[X] be monic, irreducible over K and of natural degree greater than one. Given a nonzero c∈O_K, there exists a height-one prime ideal not containing c such that f(w) does not belong to that prime ideal for any w∈O_K.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertFrobenius.lean#L126-L200

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Theorems.hex_f4.hex_89.Thm_NumberField_Chebotarev_hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
import Theorems.hex_e6.hex_83.Thm_NumberField_Chebotarev_hia_infinite_frobeniusPrimeSet
import Theorems.hex_c7.hex_7b.Thm_POLY_exists_forall_smul_ne

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]` be monic, irreducible over `K` and of degree
greater than one. Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K`
has `f(w) ∈ 𝔭`. By Jordan's lemma the Galois group of the splitting field `L` of `f`, acting
transitively on the roots, contains an element `σ` fixing no root; by the Chebotarev density
theorem `σ` is a Frobenius element at a prime `𝔔` of `𝓞_L` above infinitely many primes `𝔭`. If
`f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`, hence `w ≡ σ α (mod 𝔔)`, and `α - σ α ∈ 𝔔`;
this happens only for the finitely many `𝔭` dividing the norm of the product of the differences
of distinct roots.

## Main results

* `POLY.exists_forall_smul_ne`: **Jordan's lemma**, a finite group acting transitively on a
  finite set with more than one element contains an element without fixed points.
* `POLY.Polynomial.irreducible_scaleRoots`: scaling the roots of an irreducible polynomial over
  a field by a nonzero element preserves irreducibility.
* `POLY.Polynomial.exists_notMem_forall_eval_notMem`: an irreducible monic polynomial over
  `𝓞_K` of degree greater than one has no root modulo some prime not containing a given nonzero
  element.

The Chebotarev density theorem is TauCeti's `NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4 (Hilbert's irreducibility theorem over number fields, with arithmetic
  progressions), where the corresponding step uses reduction modulo primes of degree one.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440, Theorem 1.
-/

open Polynomial IsDedekindDomain
open scoped NumberField

namespace POLY





namespace Polynomial





variable {K : Type*} [Field K] [NumberField K]

/-- **An irreducible polynomial has no root modulo infinitely many primes.** Let `f ∈ 𝓞_K[x]`
be monic, irreducible over `K` and of degree greater than one, and let `c ∈ 𝓞_K` be nonzero.
There is a prime `𝔭` of `𝓞_K` with `c ∉ 𝔭` such that no `w ∈ 𝓞_K` has `f(w) ∈ 𝔭`. -/
theorem exists_notMem_forall_eval_notMem [NumberField.Chebotarev.DensityInputs K] {f : (𝓞 K)[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) {c : 𝓞 K}
    (hc : c ≠ 0) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K), c ∉ 𝔭.asIdeal ∧ ∀ w : 𝓞 K, f.eval w ∉ 𝔭.asIdeal := by sorry

end Polynomial

end POLY
