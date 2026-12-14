-- Prove2me | Theorems.hex_9d.hex_a6.Thm_FourCubes_Minimum_minimum_shifted_slice_fixes_intersection
-- name    : FourCubes.Minimum.minimum_shifted_slice_fixes_intersection
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:52.25882+00:00
-- url     : https://prove2.me/theorems/9da6b7ba-1285-5659-a8d4-4aa1eaafacd4
-- title:
--   The shifted slice fixes the intersection algebra
-- statement:
--   Let K⊆F be fields and inc an injective K-algebra map from the test polynomial ring. For a polynomial in the defined intersection algebra, its image under the shifted slice equals inc of that polynomial.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L536-L563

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













































/-- The shifted slice fixes the entire intersection. This follows by
checking the polynomial generators and cancelling a nonzero denominator
in the polynomial fraction certificate. -/
theorem minimum_shifted_slice_fixes_intersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) :
    minimumShiftedSliceMap ω includePoly p = includePoly p := by sorry



















section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
