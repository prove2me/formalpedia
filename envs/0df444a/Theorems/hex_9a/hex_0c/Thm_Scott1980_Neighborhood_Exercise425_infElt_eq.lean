-- Prove2me | Theorems.hex_9a.hex_0c.Thm_Scott1980_Neighborhood_Exercise425_infElt_eq
-- name    : Scott1980.Neighborhood.Exercise425.infElt_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:35:48.401774+00:00
-- url     : https://prove2.me/theorems/9a0c5ceb-55f9-5d8f-b17c-1bb7ab6710b8
-- title:
--   Exercise425: inf Elt eq
-- statement:
--   `1^∞ = 1·1^∞`: the infinite sequence is fixed by the successor.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L197-L198
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L197-L198

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise425.infElt_eq : consMap.toElementMap infElt = infElt := by sorry
