-- Prove2me | Theorems.hex_8d.hex_7e.Thm_FourCubes_Minimum_minimum_linearNumerator_eq_sum
-- name    : FourCubes.Minimum.minimum_linearNumerator_eq_sum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:10.697016+00:00
-- url     : https://prove2.me/theorems/8d7ef85e-3a59-5403-9387-1e39ed41b6fd
-- title:
--   Cleared numerator of a linear combination of shifted coordinates
-- statement:
--   For a field K, ω in K and three coefficients c_k, the linear numerator formed using the base-point values of c equals the sum of c_k times the three defined shifted numerators.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L664-L680

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare

set_option autoImplicit false

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial




























































/-- The original common-denominator numerator is the same linear
combination of the three shifted numerators. -/
theorem minimum_linearNumerator_eq_sum {K : Type*} [Field K]
    (ω : K) (coeff : Fin 3 → K) :
    linearNumerator coeff (minimumBaseLinearValue ω coeff) =
      ∑ k : Fin 3, C (coeff k) * minimumShiftedNumerator ω k := by sorry




section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
