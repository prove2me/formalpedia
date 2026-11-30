-- Prove2me | Theorems.hex_a6.hex_7a.Thm_Scott1980_Neighborhood_atomUEmpty_congr
-- name    : Scott1980.Neighborhood.atomUEmpty_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:12:30.927151+00:00
-- url     : https://prove2.me/theorems/a67ab86d-df10-5f98-a1f6-6881333ec6d3
-- title:
--   Neighborhood: atom UEmpty congr
-- statement:
--   The Neighborhood construction uses the atom UEmpty congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L533-L537
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L533-L537

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_congr {n k k' : ℕ} (h : ∀ i < n, deltaOf k i = deltaOf k' i) :
    atomUEmpty P n k = atomUEmpty P n k' := by sorry
