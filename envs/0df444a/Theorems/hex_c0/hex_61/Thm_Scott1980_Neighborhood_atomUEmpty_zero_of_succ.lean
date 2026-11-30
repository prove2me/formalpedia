-- Prove2me | Theorems.hex_c0.hex_61.Thm_Scott1980_Neighborhood_atomUEmpty_zero_of_succ
-- name    : Scott1980.Neighborhood.atomUEmpty_zero_of_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:33.886234+00:00
-- url     : https://prove2.me/theorems/c06111ea-2fdf-5985-ae3d-96a518239b20
-- title:
--   Neighborhood: atom UEmpty zero of succ
-- statement:
--   The Neighborhood construction uses the atom UEmpty zero of succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L555-L559
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L555-L559

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_zero_of_succ {n k : ℕ} (h : atomUEmpty P (n + 1) k = 0) : atomUEmpty P n k = 0 := by sorry
