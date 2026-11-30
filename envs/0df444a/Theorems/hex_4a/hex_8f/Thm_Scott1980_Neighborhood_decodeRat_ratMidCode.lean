-- Prove2me | Theorems.hex_4a.hex_8f.Thm_Scott1980_Neighborhood_decodeRat_ratMidCode
-- name    : Scott1980.Neighborhood.decodeRat_ratMidCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:44.124063+00:00
-- url     : https://prove2.me/theorems/4a8f8cbc-67ce-59d1-bb9a-bd5911a88c6a
-- title:
--   Neighborhood: decode Rat rat Mid Code
-- statement:
--   **Correctness of `ratMidCode`**: it decodes to the arithmetic mean of the two decoded
--   rationals.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L281-L297
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L281-L297

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_ratMidCode (c1 c2 : ℕ) :
    decodeRat (ratMidCode (Nat.pair c1 c2)) = (decodeRat c1 + decodeRat c2) / 2 := by sorry
