-- Prove2me | Theorems.hex_a3.hex_c8.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_le_mul_self
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_le_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:46:54.211687+00:00
-- url     : https://prove2.me/theorems/a3c8a3c5-599a-5e29-9c78-532f3289d894
-- title:
--   Exercise722: stream Arrow le mul self
-- statement:
--   **`σ⃗ ≤ σ⃗·σ⃗`**: `σ⃗·σ⃗` is itself a fixed point of `x ↦ σ·x` (by associativity and `σ⃗ = σ·σ⃗`),
--   and `σ⃗` is the *least* such fixed point (`fixElement_le_of_toElementMap_le`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L354-L360
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L354-L360

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_le_mul_self (σ : List Bool) :
    streamArrow σ ≤ mulElem (streamArrow σ) (streamArrow σ) := by sorry
