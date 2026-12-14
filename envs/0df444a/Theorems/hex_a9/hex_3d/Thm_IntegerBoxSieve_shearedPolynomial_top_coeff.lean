-- Prove2me | Theorems.hex_a9.hex_3d.Thm_IntegerBoxSieve_shearedPolynomial_top_coeff
-- name    : IntegerBoxSieve.shearedPolynomial_top_coeff
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:57:05.498146+00:00
-- url     : https://prove2.me/theorems/a93db954-3f48-57b9-9245-26ebfdc359d1
-- title:
--   Top coefficient under polynomial shear
-- statement:
--   For a multivariate polynomial f over a commutative ring, the natural univariate degree after shearing is at most the total degree D of f. The coefficient of degree D is the constant polynomial given by evaluating the homogeneous component of degree D at (1,c).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/PolynomialShear.lean#L49-L110

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear

set_option autoImplicit false

namespace IntegerBoxSieve

open MvPolynomial











/-- The degree in the distinguished variable is at most the total
degree. Its coefficient in that degree is the top homogeneous part
evaluated in the direction given by the shear. -/
theorem shearedPolynomial_top_coeff {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).natDegree ≤ f.totalDegree ∧
    (shearedPolynomial c f).coeff f.totalDegree =
      C ((homogeneousComponent f.totalDegree f).eval (Fin.cases 1 c)) := by sorry









end IntegerBoxSieve
