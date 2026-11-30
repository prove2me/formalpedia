-- Prove2me | Theorems.hex_54.hex_ad.Thm_Scott1980_Neighborhood_splitVRight_eq_of_congr
-- name    : Scott1980.Neighborhood.splitVRight_eq_of_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:14.682886+00:00
-- url     : https://prove2.me/theorems/54adc9e6-a06d-535e-8e47-27442f5d7b0f
-- title:
--   Neighborhood: split VRight eq of congr
-- statement:
--   **`splitVRight`'s raw index is presentation-independent** (stronger than `right_congr` needs),
--   the same argument as `splitVLeft_eq_of_congr`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L492-L500
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L492-L500

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitVRight_eq_of_congr {n n' : ℕ} (hn : VX n = VX n') :
    splitVRight n = splitVRight n' := by sorry
