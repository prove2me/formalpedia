-- Prove2me | Theorems.hex_cb.hex_72.Thm_Scott1980_Neighborhood_Sub8_6_subApprox_le_idMap
-- name    : Scott1980.Neighborhood.Sub8_6.subApprox_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:42:48.416783+00:00
-- url     : https://prove2.me/theorems/cb72d865-cc0a-5b8a-ae30-339ece8a9b41
-- title:
--   Sub8 6: sub Approx le id Map
-- statement:
--   **`subApprox` is a projection**: `subApprox ≤ idMap`, from `subFilter φ ≤ φ`, itself
--   inherited from `sub_le`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L373-L379
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L373-L379

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6

theorem Scott1980.Neighborhood.Sub8_6.subApprox_le_idMap : subApprox ≤ idMap (funSpace E E) := by sorry
