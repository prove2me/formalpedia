-- Prove2me | Theorems.hex_9b.hex_bc.Thm_Scott1980_Neighborhood_le_idMap_lamComb
-- name    : Scott1980.Neighborhood.le_idMap_lamComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:02.237371+00:00
-- url     : https://prove2.me/theorems/9bbc17b0-834a-52d4-a52a-c7a1523c9a3a
-- title:
--   Neighborhood: le id Map lam Comb
-- statement:
--   **Proposition 8.10, `→`-case (the `lamComb` half), projection.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L169-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L169-L177

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.le_idMap_lamComb {a b : ApproximableMap U U} (ha : a ≤ idMap U) (hb : b ≤ idMap U) :
    lamComb a b ≤ idMap (funSpace U U) := by sorry
