-- Prove2me | Theorems.hex_59.hex_98.Thm_FourCubes_Minimum_minimum_line_product_degree_split
-- name    : FourCubes.Minimum.minimum_line_product_degree_split
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:33:54.015611+00:00
-- url     : https://prove2.me/theorems/59989070-7738-5d54-b001-568872830007
-- title:
--   Degree splitting for a joining-line product
-- statement:
--   For nonzero d,e in N^7 with d_6+e_6=1, exactly one has final degree zero and the other has final degree one; the former has a positive coordinate among its first six slots.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L502-L525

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








































/-- Splitting a line degree forces exactly one factor to have U-degree
one. If neither factor has degree zero, the constant factor has a
positive e-weight. -/
theorem minimum_line_product_degree_split {d e : Fin 7 → ℕ}
    (hU : (d+e) 6 = 1) (hd : d ≠ 0) (he : e ≠ 0) :
    (d 6 = 0 ∧ e 6 = 1 ∧ ∃ k : Fin 6, 0 < d ⟨k.val, by omega⟩) ∨
      (e 6 = 0 ∧ d 6 = 1 ∧ ∃ k : Fin 6, 0 < e ⟨k.val, by omega⟩) := by sorry
























section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
