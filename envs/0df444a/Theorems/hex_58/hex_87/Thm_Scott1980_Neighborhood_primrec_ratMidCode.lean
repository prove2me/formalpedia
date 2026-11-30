-- Prove2me | Theorems.hex_58.hex_87.Thm_Scott1980_Neighborhood_primrec_ratMidCode
-- name    : Scott1980.Neighborhood.primrec_ratMidCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:13:59.653601+00:00
-- url     : https://prove2.me/theorems/5887a5ce-627a-5324-8ce8-b5c96c883eb2
-- title:
--   Neighborhood: primrec rat Mid Code
-- statement:
--   The Neighborhood construction uses the primrec rat Mid Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L249-L266
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L249-L266

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_ratMidCode : Nat.Primrec ratMidCode := by sorry
