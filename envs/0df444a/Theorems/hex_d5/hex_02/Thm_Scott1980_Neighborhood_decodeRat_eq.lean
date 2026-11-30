-- Prove2me | Theorems.hex_d5.hex_02.Thm_Scott1980_Neighborhood_decodeRat_eq
-- name    : Scott1980.Neighborhood.decodeRat_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:58:38.317304+00:00
-- url     : https://prove2.me/theorems/d502d72b-1eca-566d-8c28-f2b6411f1219
-- title:
--   Neighborhood: decode Rat eq
-- statement:
--   The Neighborhood construction uses the decode Rat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L122-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L122-L124

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRat_eq (c : ℕ) :
    decodeRat c = mkRat ((qNumP c : ℤ) - (qNumN c : ℤ)) (qDen c) := by sorry
