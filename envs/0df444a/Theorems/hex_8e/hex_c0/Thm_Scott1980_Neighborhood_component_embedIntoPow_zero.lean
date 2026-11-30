-- Prove2me | Theorems.hex_8e.hex_c0.Thm_Scott1980_Neighborhood_component_embedIntoPow_zero
-- name    : Scott1980.Neighborhood.component_embedIntoPow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:47.657237+00:00
-- url     : https://prove2.me/theorems/8ec0548d-ca07-51b3-accd-0a8e9240f413
-- title:
--   Neighborhood: component embed Into Pow zero
-- statement:
--   The head of the singleton stack `⟨x, ⊥, ⊥, …⟩` is `x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L45-L47
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L45-L47

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.component_embedIntoPow_zero (x : V.Element) :
    component ((embedIntoPow V).toElementMap x) 0 = x := by sorry
