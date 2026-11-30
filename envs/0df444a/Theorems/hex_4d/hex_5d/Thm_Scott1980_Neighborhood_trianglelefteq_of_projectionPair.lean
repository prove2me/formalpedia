-- Prove2me | Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair
-- name    : Scott1980.Neighborhood.trianglelefteq_of_projectionPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:25.121543+00:00
-- url     : https://prove2.me/theorems/4d5d3c42-b80f-5941-a44f-530a8981aadc
-- title:
--   Neighborhood: trianglelefteq of projection Pair
-- statement:
--   **Lemma 6.15 (Scott 1981, PRG-19).** A projection pair `i : D → E`, `j : E → D` with
--   `j ∘ i = I_D` and `i ∘ j ⊆ I_E` exhibits `D` as a subdomain of `E`: `D ⊴ E`. This is the converse
--   of Proposition 6.12 (`Subsystem.projectionPair`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Lemma615.lean#L248-L250
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Lemma615.lean#L248-L250

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable (i : ApproximableMap D E) (j : ApproximableMap E D)

theorem Scott1980.Neighborhood.trianglelefteq_of_projectionPair (hji : j.comp i = idMap D)
    (hij : i.comp j ≤ idMap E) : D ⊴ E := by sorry
