-- Prove2me | Theorems.hex_94.hex_b3.Thm_Scott1980_Neighborhood_affine_nonempty
-- name    : Scott1980.Neighborhood.affine_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:01:42.652926+00:00
-- url     : https://prove2.me/theorems/94b3d621-17d3-50da-8f02-2b324aa3fd01
-- title:
--   Neighborhood: affine nonempty
-- statement:
--   The Neighborhood construction uses the affine nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L115-L116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L115-L116

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.affine_nonempty {k ℓ : ℕ} (hℓ : ℓ < 2 ^ k) : (affine k ℓ).Nonempty := by sorry
