-- Prove2me | Theorems.hex_4e.hex_7c.Thm_Scott1980_Neighborhood_qDen_pos
-- name    : Scott1980.Neighborhood.qDen_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:52.896769+00:00
-- url     : https://prove2.me/theorems/4e7cf60a-4d69-5ee1-9f7c-54f1ee5b98d3
-- title:
--   Neighborhood: q Den pos
-- statement:
--   The Neighborhood construction uses the q Den pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L120-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L120-L120

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.qDen_pos (c : ℕ) : 0 < qDen c := by sorry
