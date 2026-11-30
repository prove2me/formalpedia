-- Prove2me | Theorems.hex_79.hex_bf.Thm_Scott1980_Neighborhood_isProjection_arrowComb
-- name    : Scott1980.Neighborhood.isProjection_arrowComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:43.704392+00:00
-- url     : https://prove2.me/theorems/79bf95dc-19f6-5831-8bd1-e63b49b59554
-- title:
--   Neighborhood: is Projection arrow Comb
-- statement:
--   **Proposition 8.10 (Scott 1981, PRG-19), `→`-case.** `a, b` projections `⟹` `a → b` a
--   projection.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L211-L213
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L211-L213

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isProjection_arrowComb {a b : ApproximableMap U U}
    (ha : IsProjection a) (hb : IsProjection b) : IsProjection (arrowComb a b) := by sorry
