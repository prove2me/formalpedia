-- Prove2me | Theorems.hex_a1.hex_f1.Thm_Scott1980_Neighborhood_atomUEmpty_zero_or_one
-- name    : Scott1980.Neighborhood.atomUEmpty_zero_or_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:42.62088+00:00
-- url     : https://prove2.me/theorems/a1f1681a-7e45-5eac-bb86-075f07dc799a
-- title:
--   Neighborhood: atom UEmpty zero or one
-- statement:
--   The Neighborhood construction uses the atom UEmpty zero or one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L863-L866
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L863-L866

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_zero_or_one (n k : ℕ) : atomUEmpty P n k = 0 ∨ atomUEmpty P n k = 1 := by sorry
