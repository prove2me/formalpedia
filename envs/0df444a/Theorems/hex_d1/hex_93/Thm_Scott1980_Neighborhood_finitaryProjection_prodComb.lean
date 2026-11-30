-- Prove2me | Theorems.hex_d1.hex_93.Thm_Scott1980_Neighborhood_finitaryProjection_prodComb
-- name    : Scott1980.Neighborhood.finitaryProjection_prodComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:33.809163+00:00
-- url     : https://prove2.me/theorems/d193a1c0-93ee-57a3-b34f-6e4de64762a1
-- title:
--   Neighborhood: finitary Projection prod Comb
-- statement:
--   **Proposition 8.10(b), `×`-case, in full.** `a, b` finitary projections `⟹` `a × b` is a
--   finitary projection, and its fixed-point set is order-isomorphic to `D_a × D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L180-L182
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810b.lean#L180-L182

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

theorem Scott1980.Neighborhood.finitaryProjection_prodComb (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b) :
    IsFinitaryProjection (prodComb a b) := by sorry
