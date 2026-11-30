-- Prove2me | Theorems.hex_c2.hex_77.Thm_Scott1980_Neighborhood_isProjection_piD
-- name    : Scott1980.Neighborhood.isProjection_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:39.454915+00:00
-- url     : https://prove2.me/theorems/c2775a54-69eb-553f-90dd-1558d3a19a2b
-- title:
--   Neighborhood: is Projection pi D
-- statement:
--   **Scott's own hint, in full: `Π(d)` is a projection, for every `d`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L356-L357
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L356-L357

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isProjection_piD (d : ApproximableMap U U) : IsProjection (piD d) := by sorry
