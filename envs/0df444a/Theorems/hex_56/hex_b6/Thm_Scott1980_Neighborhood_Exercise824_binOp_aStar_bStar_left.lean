-- Prove2me | Theorems.hex_56.hex_b6.Thm_Scott1980_Neighborhood_Exercise824_binOp_aStar_bStar_left
-- name    : Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:08:31.505819+00:00
-- url     : https://prove2.me/theorems/56b6a303-bbb2-5414-9081-a6eb228bf660
-- title:
--   Exercise824: bin Op a Star b Star left
-- statement:
--   `(aStar s t, bStar s t)` is a *genuine* fixed point of the pair `(s, t)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L343-L346
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L343-L346

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.binOp_aStar_bStar_left (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    binOp s (aStar s t) (bStar s t) = aStar s t := by sorry
