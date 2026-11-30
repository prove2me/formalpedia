-- Prove2me | Theorems.hex_81.hex_0f.Thm_Scott1980_Neighborhood_presentedIntervals_map_qpClipGe
-- name    : Scott1980.Neighborhood.presentedIntervals_map_qpClipGe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:22.661473+00:00
-- url     : https://prove2.me/theorems/810f2ce4-4f7b-466d-abef-e5a50428031f
-- title:
--   Neighborhood: presented Intervals map qp Clip Ge
-- statement:
--   The Neighborhood construction uses the presented Intervals map qp Clip Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L58-L66
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L58-L66

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.presentedIntervals_map_qpClipGe (m : ℚ) (L : List (ℚ × ℚ)) :
    presentedIntervals (L.map (qpClipGe m)) = presentedIntervals L ∩ Set.Ici m := by sorry
