-- Prove2me | Theorems.hex_4e.hex_c0.Thm_Scott1980_Neighborhood_PeanoModel_exists_unique_left
-- name    : Scott1980.Neighborhood.PeanoModel.exists_unique_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:33.018174+00:00
-- url     : https://prove2.me/theorems/4ec08f91-fa92-5b65-8a0a-fc1bae5d7436
-- title:
--   Peano Model: exists unique left
-- statement:
--   Dually (by `Graph.swap`), each element of the right model is related to exactly one element of
--   the left model.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L126-L129
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L126-L129

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}

theorem Scott1980.Neighborhood.PeanoModel.exists_unique_left (P : PeanoModel M) (Q : PeanoModel N) (n : N) :
    ∃! m, Graph P Q m n := by sorry
