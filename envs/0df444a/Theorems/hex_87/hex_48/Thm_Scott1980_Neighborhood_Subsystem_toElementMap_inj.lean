-- Prove2me | Theorems.hex_87.hex_48.Thm_Scott1980_Neighborhood_Subsystem_toElementMap_inj
-- name    : Scott1980.Neighborhood.Subsystem.toElementMap_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:04:42.074909+00:00
-- url     : https://prove2.me/theorems/87480881-04f3-5b60-98e1-75d701685a19
-- title:
--   Subsystem: to Element Map inj
-- statement:
--   **Element-wise description of `i` (Scott's equation).** `i(x) = {Y ∈ E ∣ ∃ X ∈ x, X ⊆ Y}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition612.lean#L97-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition612.lean#L97-L103

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
variable {D E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Subsystem.toElementMap_inj (h : D ◁ E) (x : D.Element) {Y : Set α} :
    (h.inj.toElementMap x).mem Y ↔ E.mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y := by sorry
