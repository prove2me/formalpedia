-- Prove2me | Theorems.hex_86.hex_e6.Thm_Scott1980_Neighborhood_isRetraction_lamComb
-- name    : Scott1980.Neighborhood.isRetraction_lamComb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:32:45.885424+00:00
-- url     : https://prove2.me/theorems/86e6ef78-f45b-59ed-8823-8a28849169f8
-- title:
--   Neighborhood: is Retraction lam Comb
-- statement:
--   **Proposition 8.10, `→`-case (the `lamComb` half), retraction.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L156-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L156-L166

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isRetraction_lamComb {a b : ApproximableMap U U} (ha : IsRetraction a)
    (hb : IsRetraction b) : IsRetraction (lamComb a b) := by sorry
