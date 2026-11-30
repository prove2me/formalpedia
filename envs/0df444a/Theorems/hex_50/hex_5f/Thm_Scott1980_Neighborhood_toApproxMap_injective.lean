-- Prove2me | Theorems.hex_50.hex_5f.Thm_Scott1980_Neighborhood_toApproxMap_injective
-- name    : Scott1980.Neighborhood.toApproxMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:24:34.972782+00:00
-- url     : https://prove2.me/theorems/505f4d22-520f-577a-83c5-9b76a8674cdd
-- title:
--   Neighborhood: to Approx Map injective
-- statement:
--   The Neighborhood construction uses the to Approx Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L331-L333
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L331-L333

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toApproxMap_injective {a b : (funSpace D E).Element} (h : toApproxMap a = toApproxMap b) :
    a = b := by sorry
