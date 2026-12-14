-- Prove2me | Theorems.hex_51.hex_2d.Thm_IntegerBoxSieve_shearedPolynomial_map
-- name    : IntegerBoxSieve.shearedPolynomial_map
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:56:11.21836+00:00
-- url     : https://prove2.me/theorems/512dca9c-b899-582c-b543-32c75294e2f8
-- title:
--   Sheared polynomials commute with coefficient maps
-- statement:
--   For a homomorphism g between commutative rings, shearing a polynomial by c and mapping its coefficients gives the same univariate polynomial as mapping first and shearing by the mapped vector g(c).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/PolynomialShear.lean#L112-L126

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial













/-- The shear commutes with reduction of coefficients. -/
theorem shearedPolynomial_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).map (map g) = shearedPolynomial (fun i => g (c i)) (map g f) := by sorry







end IntegerBoxSieve
