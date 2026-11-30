-- Prove2me | Theorems.hex_93.hex_2c.Thm_Scott1980_Neighborhood_deltaOf_eq_true_iff
-- name    : Scott1980.Neighborhood.deltaOf_eq_true_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:59:30.197051+00:00
-- url     : https://prove2.me/theorems/932c531b-020a-4251-9a23-f3603dfbf2a8
-- title:
--   Neighborhood: delta Of eq true iff
-- statement:
--   The Neighborhood construction uses the delta Of eq true iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L367-L368
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L367-L368

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.deltaOf_eq_true_iff (k i : ℕ) : deltaOf k i = true ↔ (k / 2 ^ i) % 2 = 1 := by sorry
