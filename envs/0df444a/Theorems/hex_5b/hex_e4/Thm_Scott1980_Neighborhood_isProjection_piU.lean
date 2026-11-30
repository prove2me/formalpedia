-- Prove2me | Theorems.hex_5b.hex_e4.Thm_Scott1980_Neighborhood_isProjection_piU
-- name    : Scott1980.Neighborhood.isProjection_piU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:37.831874+00:00
-- url     : https://prove2.me/theorems/5be4a4cc-a823-5dd8-acad-bdc0483ec4d5
-- title:
--   Neighborhood: is Projection pi U
-- statement:
--   **`Π(d)`, regarded as living in `𝒰` (`piU d`), is a projection, for every `d`.** Half of "for
--   `d` a polymorphic type, `Π(d)` is a type" (Definition 8.3's `IsProjection` clause) — Scott's own
--   "it is easy to check" — obtained "for free" from `isProjection_piD` via the same conjugation
--   gadget (`isProjection_conjArrow`) used for `subU` in Step 1. Note this does not even need `d` to
--   be a polymorphic type.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L364-L365
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L364-L365

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isProjection_piU (d : ApproximableMap U U) : IsProjection (piU d) := by sorry
