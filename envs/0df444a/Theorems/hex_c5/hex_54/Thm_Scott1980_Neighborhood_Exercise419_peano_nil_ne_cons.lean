-- Prove2me | Theorems.hex_c5.hex_54.Thm_Scott1980_Neighborhood_Exercise419_peano_nil_ne_cons
-- name    : Scott1980.Neighborhood.Exercise419.peano_nil_ne_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:23:03.548914+00:00
-- url     : https://prove2.me/theorems/c554eb8e-4b96-56d6-920d-65fc770ff284
-- title:
--   Exercise419: peano nil ne cons
-- statement:
--   **Exercise 4.19 — Peano (i) for `{0,1}*`.** `Λ` is not a successor: `[] ≠ b :: σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L51-L52
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L51-L52

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44

theorem Scott1980.Neighborhood.Exercise419.peano_nil_ne_cons (b : Bool) (σ : Str) : ([] : Str) ≠ b :: σ := by sorry
