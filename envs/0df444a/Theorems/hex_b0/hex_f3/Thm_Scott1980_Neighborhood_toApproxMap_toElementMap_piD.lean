-- Prove2me | Theorems.hex_b0.hex_f3.Thm_Scott1980_Neighborhood_toApproxMap_toElementMap_piD
-- name    : Scott1980.Neighborhood.toApproxMap_toElementMap_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:52.282061+00:00
-- url     : https://prove2.me/theorems/b0f3fd26-13ae-554c-9720-880756fe0bdb
-- title:
--   Neighborhood: to Approx Map to Element Map pi D
-- statement:
--   **`piD d`, transported through `funSpaceEquiv`, is exactly `piDApply d`.** Mirrors
--   `toApproxMap_toElementMap_lamComb`/`toApproxMap_toElementMap_expMap`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L290-L294
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L290-L294

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toApproxMap_toElementMap_piD (d : ApproximableMap U U) (φ : (funSpace U U).Element) :
    toApproxMap ((piD d).toElementMap φ) = piDApply d (toApproxMap φ) := by sorry
