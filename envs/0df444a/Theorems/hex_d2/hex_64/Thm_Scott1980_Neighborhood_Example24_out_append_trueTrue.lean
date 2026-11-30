-- Prove2me | Theorems.hex_d2.hex_64.Thm_Scott1980_Neighborhood_Example24_out_append_trueTrue
-- name    : Scott1980.Neighborhood.Example24.out_append_trueTrue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:34.73013+00:00
-- url     : https://prove2.me/theorems/d264b78f-7cbf-5096-b688-1e75ba1a4aee
-- title:
--   Example24: out append true True
-- statement:
--   **A second consecutive `1` changes nothing.** `out([1,1]++τ) = out([1]++τ)`: once inside the
--   run of `1`'s, an extra `1` is simply swallowed by `del`. (Exercise 2.17's second equation, at the
--   token level — the recursive step behind the uniqueness argument for `runMap`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L101-L101
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L101-L101

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.out_append_trueTrue (τ : Str) : out ([true, true] ++ τ) = out ([true] ++ τ) := by sorry
