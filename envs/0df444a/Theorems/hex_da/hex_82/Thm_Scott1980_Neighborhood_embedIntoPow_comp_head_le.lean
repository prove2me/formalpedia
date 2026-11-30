-- Prove2me | Theorems.hex_da.hex_82.Thm_Scott1980_Neighborhood_embedIntoPow_comp_head_le
-- name    : Scott1980.Neighborhood.embedIntoPow_comp_head_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:24.564816+00:00
-- url     : https://prove2.me/theorems/da823006-8620-56f8-af2c-3ce89c086fb0
-- title:
--   Neighborhood: embed Into Pow comp head le
-- statement:
--   **`embedIntoPow ∘ head ≤ id`**: re-stacking after reading only the head can only forget
--   information (all coordinates past the head collapse to `⊥`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L61-L69
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L61-L69

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.embedIntoPow_comp_head_le : (embedIntoPow V).comp (head V) ≤ idMap (iterSys V) := by sorry
