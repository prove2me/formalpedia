-- Prove2me | Theorems.hex_89.hex_d7.Thm_Scott1980_Neighborhood_trianglelefteq_trans
-- name    : Scott1980.Neighborhood.trianglelefteq_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:21.414058+00:00
-- url     : https://prove2.me/theorems/89d7ff52-dfcf-5900-831f-1ed8c9a8883c
-- title:
--   Neighborhood: trianglelefteq trans
-- statement:
--   **`⊴` is transitive.** `D ⊴ E` and `E ⊴ F` give `D ⊴ F`: unfold both to a subsystem `D' ◁ E`
--   (`D ≅ᴰ D'`) and `E' ◁ F` (`E ≅ᴰ E'`); `ProjPair.ofSubsystem` turns `D' ◁ E`/`E' ◁ F` into projection
--   pairs, `ProjPair.ofIso` turns `E ≅ᴰ E'` into one too, and composing all three (`ProjPair.comp`) gives
--   a projection pair `D' ⇄ F`, hence `D' ⊴ F` (Lemma 6.15). Gluing back `D ≅ᴰ D'` on the left
--   (`trianglelefteq_of_isomorphic_left`) finishes.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L147-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L147-L155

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

theorem Scott1980.Neighborhood.trianglelefteq_trans {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
    {F : NeighborhoodSystem γ} (h1 : D ⊴ E) (h2 : E ⊴ F) : D ⊴ F := by sorry
