-- Prove2me | Theorems.hex_c1.hex_23.Thm_Scott1980_Neighborhood_Exercise824_binOp_aStar_bStar_right
-- name    : Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:10:00.961018+00:00
-- url     : https://prove2.me/theorems/c12357cc-e924-44db-af47-abfe6af45b30
-- title:
--   Exercise824: bin Op a Star b Star right
-- statement:
--   `(aStar s t, bStar s t)` is a *genuine* fixed point of the pair `(s, t)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L349-L352
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L349-L352

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_right (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    binOp t (aStar s t) (bStar s t) = bStar s t := by sorry
