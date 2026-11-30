-- Prove2me | Theorems.hex_ca.hex_2b.Thm_Scott1980_Neighborhood_funSpace_dom_trianglelefteq
-- name    : Scott1980.Neighborhood.funSpace_dom_trianglelefteq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:19.785341+00:00
-- url     : https://prove2.me/theorems/ca2b8042-3880-53be-97bb-ffb509f8c5d0
-- title:
--   Neighborhood: fun Space dom trianglelefteq
-- statement:
--   **Contravariant functoriality of `⊴` in the function-space's domain argument.** `A ⊴ B ⟹
--   (A → C) ⊴ (B → C)` for any `C`: precompose/postcompose with the given projection pair via
--   `expMap`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L78-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L78-L93

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β γ δ : Type*}

theorem Scott1980.Neighborhood.funSpace_dom_trianglelefteq {A : NeighborhoodSystem α} {B : NeighborhoodSystem β}
    (C : NeighborhoodSystem γ) (h : A ⊴ B) : funSpace A C ⊴ funSpace B C := by sorry
