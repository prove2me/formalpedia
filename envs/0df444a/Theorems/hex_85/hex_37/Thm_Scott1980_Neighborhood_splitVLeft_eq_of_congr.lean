-- Prove2me | Theorems.hex_85.hex_37.Thm_Scott1980_Neighborhood_splitVLeft_eq_of_congr
-- name    : Scott1980.Neighborhood.splitVLeft_eq_of_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:11.408145+00:00
-- url     : https://prove2.me/theorems/85378adb-7f2f-5aad-af6b-e16814a67b6f
-- title:
--   Neighborhood: split VLeft eq of congr
-- statement:
--   **`splitVLeft`'s raw index is presentation-independent** (stronger than `left_congr` needs):
--   two codes presenting the same `VX`-set produce the *literally identical* `splitVLeft` index, since
--   `splitVMin_congr` forces `splitVUpsampled`/`splitVBit` to agree exactly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L480-L488
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L480-L488

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitVLeft_eq_of_congr {n n' : ℕ} (hn : VX n = VX n') :
    splitVLeft n = splitVLeft n' := by sorry
