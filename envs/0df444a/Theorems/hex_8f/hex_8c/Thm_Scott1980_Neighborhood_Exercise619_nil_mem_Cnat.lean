-- Prove2me | Theorems.hex_8f.hex_8c.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_Cnat
-- name    : Scott1980.Neighborhood.Exercise619.nil_mem_Cnat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:54.965151+00:00
-- url     : https://prove2.me/theorems/8f8cadc3-8e57-5cea-a2b6-7be882b9d7bd
-- title:
--   Exercise619: nil mem Cnat
-- statement:
--   `Λ ∈ tok(Cnat)`, so `Cnat` is a rooted constant.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L85-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L85-L85

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.nil_mem_Cnat : ([] : Str) ∈ Cnat.sys.master := by sorry
