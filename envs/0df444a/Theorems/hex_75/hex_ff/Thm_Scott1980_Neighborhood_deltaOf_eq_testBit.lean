-- Prove2me | Theorems.hex_75.hex_ff.Thm_Scott1980_Neighborhood_deltaOf_eq_testBit
-- name    : Scott1980.Neighborhood.deltaOf_eq_testBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:34.356266+00:00
-- url     : https://prove2.me/theorems/75ff924e-7186-56d7-ab98-b00ae86e56c3
-- title:
--   Neighborhood: delta Of eq test Bit
-- statement:
--   The Neighborhood construction uses the delta Of eq test Bit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L692-L693
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L692-L693

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.deltaOf_eq_testBit (k i : ℕ) : deltaOf k i = k.testBit i := by sorry
