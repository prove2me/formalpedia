-- Prove2me | Theorems.hex_65.hex_24.Thm_FourCubes_Minimum_component_zero_on_ideal_square
-- name    : FourCubes.Minimum.component_zero_on_ideal_square
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:31:22.54975+00:00
-- url     : https://prove2.me/theorems/6524fad5-47b2-583d-9d6d-97fe5fd2c691
-- title:
--   A graded projection vanishes on the square of an ideal
-- statement:
--   Let I be an ideal in a K-algebra A with K-linear grade projections. Assume every member of I decomposes as a finite sum of components in I. For a fixed degree γ assume the projection kills products of components of other total degree and that products of two components in I of total degree γ are zero. Then the γ projection vanishes on I².
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L13-L41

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

/-- Extend vanishing on homogeneous products to the entire ideal square.
The finite decomposition is needed only for members of the origin ideal. -/
theorem component_zero_on_ideal_square
    (I : Ideal A) (project : Γ → A →ₗ[K] A) (degree : Γ)
    (hdecompose : ∀ a ∈ I, ∃ support : Finset Γ,
      (∑ d ∈ support, project d a) = a ∧ ∀ d ∈ support, project d a ∈ I)
    (hwrong : ∀ d e a b, d + e ≠ degree →
      project degree (project d a * project e b) = 0)
    (hmatch : ∀ d e a b, d + e = degree → project d a ∈ I → project e b ∈ I →
      project d a * project e b = 0)
    {x : A} (hx : x ∈ I ^ 2) : project degree x = 0 := by sorry



end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
