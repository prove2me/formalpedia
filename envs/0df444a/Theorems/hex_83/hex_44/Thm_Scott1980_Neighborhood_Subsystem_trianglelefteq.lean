-- Prove2me | Theorems.hex_83.hex_44.Thm_Scott1980_Neighborhood_Subsystem_trianglelefteq
-- name    : Scott1980.Neighborhood.Subsystem.trianglelefteq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:18:23.435791+00:00
-- url     : https://prove2.me/theorems/83446e89-6f46-5747-bb48-3a402e4742df
-- title:
--   Subsystem: trianglelefteq
-- statement:
--   **Proposition 6.12 + Lemma 6.15 packaged.** A subdomain relation `D ◁ E` is in particular a
--   witness of `D ⊴ E` (take `D' = D`). Together with `trianglelefteq_of_projectionPair`, this shows
--   `D ⊴ E` holds **iff** there is a projection pair `D ⇄ E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Lemma615.lean#L257-L258
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Lemma615.lean#L257-L258

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Subsystem.trianglelefteq {D E : NeighborhoodSystem α} (h : D ◁ E) : D ⊴ E := by sorry
