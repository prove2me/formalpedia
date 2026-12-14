-- Prove2me | Theorems.hex_91.hex_f0.Thm_IntegerBoxSieve_exists_eliminationCertificate
-- name    : IntegerBoxSieve.exists_eliminationCertificate
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:39:06.29931+00:00
-- url     : https://prove2.me/theorems/91f0468d-d4cc-5609-82ee-3a07e06380b3
-- title:
--   Existence of an integral elimination certificate
-- statement:
--   For a family H_i of integral polynomials in n+1 variables with a specified nonzero member, suppose all common divisors of their rational-coefficient images are units. Then the family admits the defined elimination certificate.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CoprimeEliminationCertificate.lean#L26-L54

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
import Theorems.hex_82.hex_97.Thm_IntegerBoxSieve_exists_constant_mem_span
import Theorems.hex_23.hex_17.Thm_IntegerBoxSieve_exists_shear_constant_leadingCoeff
import Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial



/-- A polynomial family with no common nonconstant rational divisor
admits integral elimination data with a constant leading coefficient. -/
theorem exists_eliminationCertificate {n : ℕ} {ι : Type*}
    (H : ι → MvPolynomial (Fin (n+1)) ℤ) (first : ι) (hfirst : H first ≠ 0)
    (hcoprime : ∀ d : MvPolynomial (Fin (n+1)) ℚ,
      (∀ i, d ∣ map (Int.castRingHom ℚ) (H i)) → IsUnit d) :
    Nonempty (EliminationCertificate H first) := by sorry







end IntegerBoxSieve
