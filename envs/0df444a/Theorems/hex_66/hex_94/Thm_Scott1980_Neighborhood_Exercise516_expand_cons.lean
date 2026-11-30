-- Prove2me | Theorems.hex_66.hex_94.Thm_Scott1980_Neighborhood_Exercise516_expand_cons
-- name    : Scott1980.Neighborhood.Exercise516.expand_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:28:15.076677+00:00
-- url     : https://prove2.me/theorems/6694497f-6705-504e-8f94-4a09c2461982
-- title:
--   Exercise516: expand cons
-- statement:
--   The Exercise516 construction uses the expand cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L57-L57
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L57-L57

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.expand_cons (b : Bool) (σ : Str) : expand (b :: σ) = b :: (!b) :: expand σ := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise516.expand_cons
