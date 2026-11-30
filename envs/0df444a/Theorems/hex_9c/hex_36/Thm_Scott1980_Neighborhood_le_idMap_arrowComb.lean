-- Prove2me | Theorems.hex_9c.hex_36.Thm_Scott1980_Neighborhood_le_idMap_arrowComb
-- name    : Scott1980.Neighborhood.le_idMap_arrowComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:39.235386+00:00
-- url     : https://prove2.me/theorems/9c36b1a5-3861-5f8d-8ab1-220e1994b6e3
-- title:
--   Neighborhood: le id Map arrow Comb
-- statement:
--   **Proposition 8.10, `→`-case, projection half.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L198-L207
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L198-L207

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.le_idMap_arrowComb {a b : ApproximableMap U U} (ha : a ≤ idMap U) (hb : b ≤ idMap U) :
    arrowComb a b ≤ idMap U := by sorry
