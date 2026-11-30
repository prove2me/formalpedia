-- Prove2me | Theorems.hex_cb.hex_2e.Thm_Scott1980_Neighborhood_finitary_sumComb
-- name    : Scott1980.Neighborhood.finitary_sumComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:35.466676+00:00
-- url     : https://prove2.me/theorems/cb2e8ffc-653b-5b9f-926b-29c0e3d6ff81
-- title:
--   Neighborhood: finitary sum Comb
-- statement:
--   **Proposition 8.10(b), `+`-case.** `a, b` finitary projections `⟹` `a + b` is finitary, with
--   witnessing domain `D_a + D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L415-L418
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L415-L418

import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u v
variable {α β : Type u} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {a b : ApproximableMap U U}
variable (a b : ApproximableMap U U)

theorem Scott1980.Neighborhood.finitary_sumComb (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitary (sumComb a b) := by sorry
