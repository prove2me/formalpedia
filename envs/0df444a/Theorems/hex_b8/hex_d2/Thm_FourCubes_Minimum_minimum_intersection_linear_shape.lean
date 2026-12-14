-- Prove2me | Theorems.hex_b8.hex_d2.Thm_FourCubes_Minimum_minimum_intersection_linear_shape
-- name    : FourCubes.Minimum.minimum_intersection_linear_shape
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:37:05.75415+00:00
-- url     : https://prove2.me/theorems/b8d22e6f-421f-5f03-b021-81d6d9df029c
-- title:
--   U-degree-one homogeneous elements of the intersection
-- statement:
--   Let inc inject the test polynomial ring over K into F. If p belongs to the defined intersection and is weighted homogeneous of degree d with d_6=1, then inc(p) is the product of the e_i^{d_i} images times a K-linear combination of the three shifted coordinates.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L607-L654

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
import Theorems.hex_9d.hex_a6.Thm_FourCubes_Minimum_minimum_shifted_slice_fixes_intersection
import Theorems.hex_73.hex_fc.Thm_FourCubes_Minimum_minimum_surviving_monomial_shape

set_option autoImplicit false

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial























































/-- A homogeneous intersection element of U-degree one has the common e
monomial times a linear form in the three shifted coordinates. -/
theorem minimum_intersection_linear_shape {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1) :
    ∃ coeff : Fin 3 → K, includePoly p =
      (∏ i : Fin 6, includePoly (X (.inl i)) ^ d ⟨i.val, by omega⟩) *
        ∑ k : Fin 3, algebraMap K F (coeff k) * minimumShiftedCoordinate ω includePoly k := by sorry









section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
