-- Prove2me | Theorems.hex_c7.hex_6f.Thm_Scott1980_Neighborhood_Exercise419_peano_cons_disjoint
-- name    : Scott1980.Neighborhood.Exercise419.peano_cons_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:25:01.097282+00:00
-- url     : https://prove2.me/theorems/c76f6a25-cd91-5693-a684-ec5bd895379e
-- title:
--   Exercise419: peano cons disjoint
-- statement:
--   **Exercise 4.19 — Peano (ii′) for `{0,1}*`.** The two successor ranges are disjoint:
--   `0σ ≠ 1τ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L60-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L60-L61

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44

theorem Scott1980.Neighborhood.Exercise419.peano_cons_disjoint (σ τ : Str) : (false :: σ) ≠ (true :: τ) := by sorry
