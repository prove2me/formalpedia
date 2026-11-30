-- Prove2me | Theorems.hex_85.hex_f7.Thm_Scott1980_Neighborhood_toElementMap_piDApply
-- name    : Scott1980.Neighborhood.toElementMap_piDApply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:52.269771+00:00
-- url     : https://prove2.me/theorems/85f7ce73-25b6-582e-a0fb-a96c43dd3207
-- title:
--   Neighborhood: to Element Map pi DApply
-- statement:
--   The Neighborhood construction uses the to Element Map pi DApply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L282-L286
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L282-L286

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toElementMap_piDApply (d f : ApproximableMap U U) (t : U.Element) :
    (piDApply d f).toElementMap t =
      (toApproxMap (jArrow.toElementMap (subU.toElementMap (d.toElementMap
          (subU.toElementMap t))))).toElementMap (f.toElementMap (subU.toElementMap t)) := by sorry
