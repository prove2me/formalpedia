-- Prove2me | Theorems.hex_b0.hex_85.Thm_Scott1980_Neighborhood_primrec_ratMinCode
-- name    : Scott1980.Neighborhood.primrec_ratMinCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:23.098337+00:00
-- url     : https://prove2.me/theorems/b08589c9-69a5-49b5-aa7a-85c69686ebfe
-- title:
--   Neighborhood: primrec rat Min Code
-- statement:
--   The Neighborhood construction uses the primrec rat Min Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L197-L198
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L197-L198

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_ratMinCode : Nat.Primrec ratMinCode := by sorry
