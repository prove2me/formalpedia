-- Prove2me | Theorems.hex_4f.hex_dc.Thm_Scott1980_Neighborhood_presentedIntervals_map_qpClipLt
-- name    : Scott1980.Neighborhood.presentedIntervals_map_qpClipLt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:06.868362+00:00
-- url     : https://prove2.me/theorems/4fdc67cc-256e-5a78-804f-e530cba79685
-- title:
--   Neighborhood: presented Intervals map qp Clip Lt
-- statement:
--   The Neighborhood construction uses the presented Intervals map qp Clip Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L48-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L48-L56

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.presentedIntervals_map_qpClipLt (m : ℚ) (L : List (ℚ × ℚ)) :
    presentedIntervals (L.map (qpClipLt m)) = presentedIntervals L ∩ Set.Iio m := by sorry
