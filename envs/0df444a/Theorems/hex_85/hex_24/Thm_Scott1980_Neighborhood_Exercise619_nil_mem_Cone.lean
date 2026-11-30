-- Prove2me | Theorems.hex_85.hex_24.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_Cone
-- name    : Scott1980.Neighborhood.Exercise619.nil_mem_Cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:03.689326+00:00
-- url     : https://prove2.me/theorems/85249533-3d6e-57c4-a5aa-0048afdfafdc
-- title:
--   Exercise619: nil mem Cone
-- statement:
--   `Λ ∈ tok(Cone)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L91-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L91-L91

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.nil_mem_Cone : ([] : Str) ∈ Cone.sys.master := by sorry
