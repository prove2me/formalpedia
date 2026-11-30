-- Prove2me | Theorems.hex_b5.hex_d0.Thm_Scott1980_Neighborhood_primrec_ratLeCode
-- name    : Scott1980.Neighborhood.primrec_ratLeCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:59.704795+00:00
-- url     : https://prove2.me/theorems/b5d004d6-7ea5-5c3a-8b5a-2362464f12d5
-- title:
--   Neighborhood: primrec rat Le Code
-- statement:
--   The Neighborhood construction uses the primrec rat Le Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L133-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L133-L145

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_ratLeCode : Nat.Primrec ratLeCode := by sorry
