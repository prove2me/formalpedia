-- Prove2me | Theorems.hex_55.hex_f2.Thm_Scott1980_Neighborhood_Example24_out_true_true
-- name    : Scott1980.Neighborhood.Example24.out_true_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:18:12.035767+00:00
-- url     : https://prove2.me/theorems/55f26603-5aa5-5f59-a0af-54e87eb7cf17
-- title:
--   Example24: out true true
-- statement:
--   Cons-form restatement of `out_append_trueTrue`, for peeling one token at a time in `key`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L108-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L108-L108

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.out_true_true (t : Str) : out (true :: true :: t) = out (true :: t) := by sorry
