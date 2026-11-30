-- Prove2me | Theorems.hex_b3.hex_d1.Thm_Scott1980_Neighborhood_Example24_out_append_trueFalse
-- name    : Scott1980.Neighborhood.Example24.out_append_trueFalse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:16:50.258165+00:00
-- url     : https://prove2.me/theorems/b3d17858-1973-5db5-a860-f36ebf011e5d
-- title:
--   Example24: out append true False
-- statement:
--   **`10` terminates the run and emits the `0`, whatever follows.** `out([1,0]++τ) = 0::τ`, for
--   every tail `τ`. (Exercise 2.17's third equation, at the token level.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L105-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L105-L105

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.out_append_trueFalse (τ : Str) : out ([true, false] ++ τ) = false :: τ := by sorry
