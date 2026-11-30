-- Prove2me | Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
-- name    : Scott1980.Neighborhood.Example43.predMap_natElem_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:29.16863+00:00
-- url     : https://prove2.me/theorems/cf38ee2f-084a-5bb2-8cbd-65533fea46bd
-- title:
--   Example43: pred Map nat Elem succ
-- statement:
--   `pred((n+1)^) = n̂`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L228-L229
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L228-L229

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.predMap_natElem_succ (k : ℕ) : predMap.toElementMap (natElem (k + 1)) = natElem k := by sorry
