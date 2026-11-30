-- Prove2me | Theorems.hex_98.hex_cb.Thm_Scott1980_Neighborhood_prod_right_trianglelefteq
-- name    : Scott1980.Neighborhood.prod_right_trianglelefteq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:20.677134+00:00
-- url     : https://prove2.me/theorems/98cbce45-32fc-5225-970f-ed5430065c47
-- title:
--   Neighborhood: prod right trianglelefteq
-- statement:
--   **Covariant functoriality of `⊴` in `prod`'s right argument.** `A ⊴ B ⟹ prod C A ⊴ prod C B`,
--   obtained from `prod_left_trianglelefteq` by conjugating with `prod`'s commutativity
--   (`Exercise315.prod_comm_isomorphic`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L130-L137
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L130-L137

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β γ δ : Type*}

theorem Scott1980.Neighborhood.prod_right_trianglelefteq {A : NeighborhoodSystem α} {B : NeighborhoodSystem β}
    (C : NeighborhoodSystem γ) (h : A ⊴ B) : prod C A ⊴ prod C B := by sorry
