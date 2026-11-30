-- Prove2me | Theorems.hex_73.hex_f1.Thm_Scott1980_Neighborhood_Exercise419_peano_cons_injective
-- name    : Scott1980.Neighborhood.Exercise419.peano_cons_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:24:52.576527+00:00
-- url     : https://prove2.me/theorems/73f191ec-efe5-5e16-a012-564108f95919
-- title:
--   Exercise419: peano cons injective
-- statement:
--   **Exercise 4.19 — Peano (ii) for `{0,1}*`.** Each successor `b ::·` is injective.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L55-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L55-L56

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44

theorem Scott1980.Neighborhood.Exercise419.peano_cons_injective {b : Bool} {σ τ : Str} (h : b :: σ = b :: τ) : σ = τ := by sorry
