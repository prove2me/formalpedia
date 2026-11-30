-- Prove2me | Theorems.hex_c4.hex_d3.Thm_Scott1980_Neighborhood_Example23_scan_append_falseTrue
-- name    : Scott1980.Neighborhood.Example23.scan_append_falseTrue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:35:29.569436+00:00
-- url     : https://prove2.me/theorems/c4d34b5b-1fa4-580d-917f-cfb8f22b6064
-- title:
--   Example23: scan append false True
-- statement:
--   **A leading `01` always commits to `false`, whatever follows.** `scan([0,1]++τ) = false`, for
--   *every* tail `τ`. (Exercise 2.16's second equation, at the token level.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L95-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L95-L97

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.scan_append_falseTrue (τ : Str) : scan ([false, true] ++ τ) = some false := by sorry
