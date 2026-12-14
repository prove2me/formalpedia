-- Prove2me | Theorems.hex_58.hex_dd.Thm_FourCubes_Minimum_minimum_origin_decomposes
-- name    : FourCubes.Minimum.minimum_origin_decomposes
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:11.251334+00:00
-- url     : https://prove2.me/theorems/58ddf9bd-c969-5e97-8b28-6cd3e530d4f4
-- title:
--   Finite homogeneous decomposition inside the origin ideal
-- statement:
--   Assume the intersection algebra is closed under every weighted homogeneous component. Every member of its origin ideal is a finite sum of those components, all lying in the same origin ideal.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L791-L819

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

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly



/-- Once componentwise closure of the intersection is available, the
ambient finite decomposition restricts to the intersection's origin ideal. -/
theorem minimum_origin_decomposes
    (hclosed : ∀ (d : Fin 7 → ℕ) (p : R₀),
      weightedHomogeneousComponent minimumVariableWeight d (p : MvPolynomial TestVariable K) ∈ R₀)
    (p : R₀) (hp : p ∈ minimumOriginIdeal ω includePoly) :
    ∃ support : Finset (Fin 7 → ℕ),
      (∑ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀)) = p ∧
      ∀ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀) ∈ minimumOriginIdeal ω includePoly := by sorry


































end Intersection
end FourCubes.Minimum
