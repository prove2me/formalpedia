-- Prove2me | Theorems.hex_86.hex_0b.Thm_Scott1980_Neighborhood_Exercise516_mergeVal_diag
-- name    : Scott1980.Neighborhood.Exercise516.mergeVal_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:03.617776+00:00
-- url     : https://prove2.me/theorems/860b6e97-1088-5cc3-b3b4-80ebc885d9c9
-- title:
--   Exercise516: merge Val diag
-- statement:
--   The diagonal value: interleaving `(s, σ)` with itself doubles.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L364-L367
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L364-L367

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.mergeVal_diag (s : Bool) (σ : Str) : mergeVal σ s σ s = (double σ, s) := by sorry
