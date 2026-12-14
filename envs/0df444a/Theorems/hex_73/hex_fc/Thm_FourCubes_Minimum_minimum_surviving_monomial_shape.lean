-- Prove2me | Theorems.hex_73.hex_fc.Thm_FourCubes_Minimum_minimum_surviving_monomial_shape
-- name    : FourCubes.Minimum.minimum_surviving_monomial_shape
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:56.058123+00:00
-- url     : https://prove2.me/theorems/73fcaad5-cbcb-5296-885d-66b397229c64
-- title:
--   Monomial shape on the slice with U-degree one
-- statement:
--   For a test monomial of weight d in N^7, assume d_6=1 and all six y-exponents are zero. Its six e-exponents equal the first six coordinates of d, and its three Z-exponents form a standard unit vector.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L583-L604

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




















































/-- A monomial of U-degree one that survives y=0 has exactly one Z factor
and a prescribed common e monomial. -/
theorem minimum_surviving_monomial_shape {m : TestVariable →₀ ℕ} {d : Fin 7 → ℕ}
    (hm : Finsupp.weight minimumVariableWeight m = d) (hU : d 6 = 1)
    (hy : ∀ i : Fin 6, m (.inr (.inl i)) = 0) :
    (∀ i : Fin 6, m (.inl i) = d ⟨i.val, by omega⟩) ∧
      ∃ k : Fin 3, ∀ l : Fin 3, m (.inr (.inr l)) = if l = k then 1 else 0 := by sorry












section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
