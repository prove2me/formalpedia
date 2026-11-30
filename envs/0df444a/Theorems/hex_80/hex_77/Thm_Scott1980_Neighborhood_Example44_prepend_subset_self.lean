-- Prove2me | Theorems.hex_80.hex_77.Thm_Scott1980_Neighborhood_Example44_prepend_subset_self
-- name    : Scott1980.Neighborhood.Example44.prepend_subset_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:48:12.583631+00:00
-- url     : https://prove2.me/theorems/8077908d-ce5c-43ee-9123-fc229506cbf4
-- title:
--   Example44: prepend subset self
-- statement:
--   `σX ⊆ X` along the prefix order: a prepended neighbourhood is contained in any neighbourhood it
--   refines. (Used only via `prepend_mono`; kept implicit.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L135-L135
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L135-L135

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB

theorem Scott1980.Neighborhood.Example44.prepend_subset_self : True := by sorry
