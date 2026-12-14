-- Prove2me | Theorems.hex_a5.hex_ac.Thm_FourCubes_Minimum_factor_degrees_of_full_specialization
-- name    : FourCubes.Minimum.factor_degrees_of_full_specialization
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:43:28.076692+00:00
-- url     : https://prove2.me/theorems/a5ac17df-d1b0-5ab7-9c11-ad0440ed6b96
-- title:
--   Degree preservation for factors under coefficient specialization
-- statement:
--   For a ring homomorphism f between integral domains and polynomials a,b, assume the image of ab is nonzero and has the same natural degree as ab. Then f(a) and f(b) each retain their natural degree.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumSpecialization.lean#L9-L34

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial

/-- If coefficient specialization preserves the full degree of a
nonzero product, it preserves the degree of each factor. -/
theorem factor_degrees_of_full_specialization
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (a b : R[X])
    (hne : (a*b).map f ≠ 0)
    (hdeg : ((a*b).map f).natDegree = (a*b).natDegree) :
    (a.map f).natDegree = a.natDegree ∧ (b.map f).natDegree = b.natDegree := by sorry







end FourCubes.Minimum
