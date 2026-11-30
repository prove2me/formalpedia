-- Prove2me | Theorems.hex_d0.hex_83.Thm_Scott1980_Neighborhood_primrec_ratLtCode
-- name    : Scott1980.Neighborhood.primrec_ratLtCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:12:41.597387+00:00
-- url     : https://prove2.me/theorems/d0833c76-0f08-5b06-b8e5-2c00a6a44a6a
-- title:
--   Neighborhood: primrec rat Lt Code
-- statement:
--   The Neighborhood construction uses the primrec rat Lt Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L163-L165
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L163-L165

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_ratLtCode : Nat.Primrec ratLtCode := by sorry
