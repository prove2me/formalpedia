-- Prove2me | Theorems.hex_8b.hex_8d.Thm_Scott1980_Neighborhood_isRetraction_prodComb
-- name    : Scott1980.Neighborhood.isRetraction_prodComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:34:04.247771+00:00
-- url     : https://prove2.me/theorems/8b8d0db7-4ec9-4e6f-8b32-10de7fd4874e
-- title:
--   Neighborhood: is Retraction prod Comb
-- statement:
--   **Proposition 8.10, `×`-case, retraction half.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L107-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L107-L113

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isRetraction_prodComb {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (prodComb a b) := by sorry
