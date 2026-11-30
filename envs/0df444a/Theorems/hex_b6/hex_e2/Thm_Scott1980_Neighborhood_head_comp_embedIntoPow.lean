-- Prove2me | Theorems.hex_b6.hex_e2.Thm_Scott1980_Neighborhood_head_comp_embedIntoPow
-- name    : Scott1980.Neighborhood.head_comp_embedIntoPow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:10:03.891723+00:00
-- url     : https://prove2.me/theorems/b6e2d81d-6c18-52d2-b664-071b5c5d1271
-- title:
--   Neighborhood: head comp embed Into Pow
-- statement:
--   **`head` retracts `embedIntoPow`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L55-L57
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L55-L57

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.head_comp_embedIntoPow : (head V).comp (embedIntoPow V) = idMap V := by sorry
