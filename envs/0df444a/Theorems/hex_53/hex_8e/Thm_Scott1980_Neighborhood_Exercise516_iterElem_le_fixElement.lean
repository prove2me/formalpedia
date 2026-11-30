-- Prove2me | Theorems.hex_53.hex_8e.Thm_Scott1980_Neighborhood_Exercise516_iterElem_le_fixElement
-- name    : Scott1980.Neighborhood.Exercise516.iterElem_le_fixElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:18:47.030146+00:00
-- url     : https://prove2.me/theorems/538e7510-ad89-5566-93af-c47a39fd0f32
-- title:
--   Exercise516: iter Elem le fix Element
-- statement:
--   Each approximant is below the least fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L236-L241
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L236-L241

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.iterElem_le_fixElement {α : Type*} {V : NeighborhoodSystem α} (f : ApproximableMap V V)
    (n : ℕ) : f.iterElem n ≤ f.fixElement := by sorry
