-- Prove2me | Theorems.hex_66.hex_d5.Thm_Scott1980_Neighborhood_primrec_ratMaxCode
-- name    : Scott1980.Neighborhood.primrec_ratMaxCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:55:59.620152+00:00
-- url     : https://prove2.me/theorems/66d53703-b1ef-5f5f-aa70-1eea1e8e5ae7
-- title:
--   Neighborhood: primrec rat Max Code
-- statement:
--   The Neighborhood construction uses the primrec rat Max Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L194-L195
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L194-L195

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_ratMaxCode : Nat.Primrec ratMaxCode := by sorry
