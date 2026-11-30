-- Prove2me | Theorems.hex_a7.hex_5f.Thm_Scott1980_Neighborhood_Example24_out_true_false
-- name    : Scott1980.Neighborhood.Example24.out_true_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:18:24.867793+00:00
-- url     : https://prove2.me/theorems/a75fc462-7b36-50d6-b638-8bdb68e20f66
-- title:
--   Example24: out true false
-- statement:
--   Cons-form restatement of `out_append_trueFalse`, for peeling one token at a time in `key`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L111-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L111-L111

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.out_true_false (t : Str) : out (true :: false :: t) = false :: t := by sorry
