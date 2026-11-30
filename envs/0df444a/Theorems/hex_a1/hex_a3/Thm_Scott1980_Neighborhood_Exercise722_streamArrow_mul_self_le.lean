-- Prove2me | Theorems.hex_a1.hex_a3.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_mul_self_le
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:47:11.906331+00:00
-- url     : https://prove2.me/theorems/a1a35193-7957-5f81-be6d-f7ba2eeefcb4
-- title:
--   Exercise722: stream Arrow mul self le
-- statement:
--   **`σ⃗·σ⃗ ≤ σ⃗`**: `σ⃗`'s membership witnesses come from *some* finite approximant `fⁿ(⊥)`
--   (`mem_fixElement`/`mem_iterElem`), and every approximant satisfies the per-`n` bound above.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L386-L391
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L386-L391

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_le (σ : List Bool) :
    mulElem (streamArrow σ) (streamArrow σ) ≤ streamArrow σ := by sorry
