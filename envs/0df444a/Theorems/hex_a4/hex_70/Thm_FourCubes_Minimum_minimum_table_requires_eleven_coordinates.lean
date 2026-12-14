-- Prove2me | Theorems.hex_a4.hex_70.Thm_FourCubes_Minimum_minimum_table_requires_eleven_coordinates
-- name    : FourCubes.Minimum.minimum_table_requires_eleven_coordinates
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:04:55.837716+00:00
-- url     : https://prove2.me/theorems/a47036e3-a09a-57a1-823d-53e33af737d7
-- title:
--   minimum table requires eleven coordinates
-- statement:
--   For the intersection algebra and cotangent table under the injectivity and Eisenstein-root assumptions, if all eleven table entries are polynomial expressions over K in n elements of the intersection algebra, then n≥11.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L1054-L1088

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
import Theorems.hex_00.hex_d1.Thm_FourCubes_Minimum_minimum_eleven_classes_independent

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




































/-- The concrete parameter count of Section 3. Any polynomial factorization
of the eleven table coordinates through intersection elements uses at least
eleven such elements. -/
theorem minimum_table_requires_eleven_coordinates (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {n : ℕ} (inverse : Fin n → R₀)
    (hfactor : ∀ l, ∃ P : MvPolynomial (Fin n) K,
      minimumCotangentTable ω includePoly hinj l = MvPolynomial.aeval inverse P) : 11 ≤ n := by sorry

end Intersection
end FourCubes.Minimum
