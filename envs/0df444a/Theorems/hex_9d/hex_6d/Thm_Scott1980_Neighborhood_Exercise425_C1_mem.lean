-- Prove2me | Theorems.hex_9d.hex_6d.Thm_Scott1980_Neighborhood_Exercise425_C1_mem
-- name    : Scott1980.Neighborhood.Exercise425.C1_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:15.020546+00:00
-- url     : https://prove2.me/theorems/9d6df0a7-aabe-4739-9d23-e82e22d0cd6c
-- title:
--   Exercise425: C1 mem
-- statement:
--   The Exercise425 construction uses the C1 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L133-L133
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise425.lean#L133-L133

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise425.C1_mem {X : Set ℕ} : C1.mem X ↔ memC1 X := by sorry
