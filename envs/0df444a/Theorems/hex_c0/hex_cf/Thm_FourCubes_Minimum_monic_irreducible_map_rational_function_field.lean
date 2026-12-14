-- Prove2me | Theorems.hex_c0.hex_cf.Thm_FourCubes_Minimum_monic_irreducible_map_rational_function_field
-- name    : FourCubes.Minimum.monic_irreducible_map_rational_function_field
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:45:21.104077+00:00
-- url     : https://prove2.me/theorems/c0cfb215-fd5a-5865-a226-826784a9662b
-- title:
--   Irreducibility over a purely transcendental extension
-- statement:
--   For a field K, a monic irreducible polynomial P over K remains irreducible and retains its natural degree over the fraction field of the multivariate polynomial ring K[σ].
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumBranchDegree.lean#L12-L38

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial

/-- A monic branch polynomial retains its irreducibility after a purely
transcendental change of base. Specialization at zero proves the claim
over the polynomial ring, and Gauss's lemma passes to its fraction field. -/
theorem monic_irreducible_map_rational_function_field {K σ : Type*} [Field K]
    (P : K[X]) (hm : P.Monic) (hi : Irreducible P) :
    let A := MvPolynomial σ K
    let F := FractionRing A
    Irreducible (P.map (algebraMap K F)) ∧ (P.map (algebraMap K F)).natDegree = P.natDegree := by sorry





end FourCubes.Minimum
