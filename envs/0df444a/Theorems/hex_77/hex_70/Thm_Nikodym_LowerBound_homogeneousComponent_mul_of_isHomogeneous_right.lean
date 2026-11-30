-- Prove2me | Theorems.hex_77.hex_70.Thm_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous_right
-- name    : Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:38.713131+00:00
-- url     : https://prove2.me/theorems/77701d55-ecd1-5117-8809-b2882ab2c15f
-- title:
--   Lower Bound: homogeneous Component mul of is Homogeneous right
-- statement:
--   Blueprint A02.h, auxiliary: the degree-`(m + e)` component of `c * y`, for a form `y` of
--   degree `e`, is `(c)_m * y`. (Named with the suffix `_right` to avoid a clash with the
--   field-specific `homogeneousComponent_mul_of_isHomogeneous` of `GradedLemmas.lean`, whose primed
--   variant has the same content; this version holds over any commutative semiring.)
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L103-L130
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L103-L130

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ R : Type*} [CommSemiring R]

theorem Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous_right {y : MvPolynomial σ R} {e : ℕ}
    (hy : y.IsHomogeneous e) (c : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent (m + e) (c * y) = homogeneousComponent m c * y := by sorry
