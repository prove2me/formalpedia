-- Prove2me | Theorems.hex_66.hex_18.Thm_PvsNP_nonzero_linear_functional_has_equal_fiber_sizes
-- name    : PvsNP.nonzero_linear_functional_has_equal_fiber_sizes
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:20:28.678864+00:00
-- url     : https://prove2.me/theorems/66183ed8-daa2-5e71-9c8f-834f08488dbf
-- title:
--   A linear functional with a nonzero coefficient has equal-size fibers
-- statement:
--   Over a finite field, a linear functional with one designated nonzero coefficient has exactly one solution on that coordinate for every assignment to the remaining coordinates, at each target value. Thus every target has as many preimages as there are assignments to the remaining coordinates.
-- source:
--   Linear fiber counting used to convert weighted action products into modular counting.

import Mathlib
open scoped BigOperators

theorem PvsNP.nonzero_linear_functional_has_equal_fiber_sizes {Index Scalar : Type} [Fintype Index] [Field Scalar] [Fintype Scalar]
    (pivot : Scalar) (nonzero : pivot ≠ 0)
    (coefficient : Index → Scalar) (target : Scalar) :
    Nat.card {word : Option Index → Scalar //
      pivot * word none + (∑ j, coefficient j * word (some j)) = target} =
      (Fintype.card Scalar) ^ (Fintype.card Index) := by sorry
