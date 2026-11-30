-- Prove2me | Theorems.hex_ab.hex_25.Thm_Scott1980_Neighborhood_UX_splitULeft
-- name    : Scott1980.Neighborhood.UX_splitULeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:52:23.910454+00:00
-- url     : https://prove2.me/theorems/ab25a8d0-202a-5903-ac55-579a51c4b68c
-- title:
--   Neighborhood: UX split ULeft
-- statement:
--   The Neighborhood construction uses the UX split ULeft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L248-L263
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L248-L263

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.UX_splitULeft (n : ℕ) :
    UX (splitULeft n) = UX n ∩ Set.Iio (decodeRat (splitMidCode n)) := by sorry
