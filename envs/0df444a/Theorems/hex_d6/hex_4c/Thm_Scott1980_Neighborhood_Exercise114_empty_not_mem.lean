-- Prove2me | Theorems.hex_d6.hex_4c.Thm_Scott1980_Neighborhood_Exercise114_empty_not_mem
-- name    : Scott1980.Neighborhood.Exercise114.empty_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:54.86324+00:00
-- url     : https://prove2.me/theorems/d64cb36f-8dfb-591f-97ae-73dfbf72a196
-- title:
--   Exercise114: empty not mem
-- statement:
--   The Exercise114 construction uses the empty not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L39-L42
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L39-L42

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise114.empty_not_mem : ¬ mem (∅ : Set ℕ) := by sorry
