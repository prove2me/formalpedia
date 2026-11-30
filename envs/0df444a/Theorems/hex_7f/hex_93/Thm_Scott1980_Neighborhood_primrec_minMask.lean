-- Prove2me | Theorems.hex_7f.hex_93.Thm_Scott1980_Neighborhood_primrec_minMask
-- name    : Scott1980.Neighborhood.primrec_minMask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:27:16.951166+00:00
-- url     : https://prove2.me/theorems/7f93a792-f1da-5f81-bcd8-362421975f6c
-- title:
--   Neighborhood: primrec min Mask
-- statement:
--   The Neighborhood construction uses the primrec min Mask property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L172-L178
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L172-L178

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_minMask : Nat.Primrec (fun t => minMask t.unpair.1 t.unpair.2) := by sorry
