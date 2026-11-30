-- Prove2me | Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
-- name    : Scott1980.Neighborhood.Exercise514.Fun_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:47.69795+00:00
-- url     : https://prove2.me/theorems/b8d33bed-4450-4661-9b60-62c1e786ad41
-- title:
--   Exercise514: Fun mono
-- statement:
--   **`Fun` is monotone in both arguments jointly.** Needed to check the `mono` axiom of the
--   neighbourhood-level approximable map built from `Fun` (Exercise 7.23).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L179-L181
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L179-L181

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.Fun_mono {u u' x x' : Set ℕ} (hu : u ⊆ u') (hx : x ⊆ x') : Fun u x ⊆ Fun u' x' := by sorry
