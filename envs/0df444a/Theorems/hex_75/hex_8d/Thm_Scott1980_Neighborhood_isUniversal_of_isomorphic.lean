-- Prove2me | Theorems.hex_75.hex_8d.Thm_Scott1980_Neighborhood_isUniversal_of_isomorphic
-- name    : Scott1980.Neighborhood.isUniversal_of_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:06.918244+00:00
-- url     : https://prove2.me/theorems/758dc13a-0db3-597f-b154-445616d35c08
-- title:
--   Neighborhood: is Universal of isomorphic
-- statement:
--   **Universality transports along isomorphism.** If `W` is universal and `W ≅ᴰ W'`, then `W'` is
--   universal too: every countable `D` embeds in `W` (`D ⊴ W`), and `W ⊴ W'` (take `D' := W'` in `⊴`'s
--   definition, using `Subsystem.refl` and the given isomorphism), so `trianglelefteq_trans` finishes.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L189-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L189-L193

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem Scott1980.Neighborhood.isUniversal_of_isomorphic {W : NeighborhoodSystem β} {W' : NeighborhoodSystem γ}
    (hW : IsUniversal.{u} W) (hWW' : W ≅ᴰ W') : IsUniversal.{u} W' := by sorry
