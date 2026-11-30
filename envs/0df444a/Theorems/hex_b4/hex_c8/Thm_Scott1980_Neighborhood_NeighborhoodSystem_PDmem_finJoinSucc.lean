-- Prove2me | Theorems.hex_b4.hex_c8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_finJoinSucc
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:11.09159+00:00
-- url     : https://prove2.me/theorems/b4c865e2-9789-508b-9393-4ab863dff977
-- title:
--   Neighborhood System: PDmem fin Join Succ
-- statement:
--   The Neighborhood System construction uses the PDmem fin Join Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L90-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L90-L91

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinSucc {m : ℕ} (xs : Fin (m + 1) → V.Element) {W : Set (Set α)} :
    (V.PDfinJoinSucc xs).mem W ↔ V.PDmemFinJoin xs W := by sorry
