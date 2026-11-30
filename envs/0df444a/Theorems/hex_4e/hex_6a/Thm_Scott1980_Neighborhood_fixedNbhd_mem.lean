-- Prove2me | Theorems.hex_4e.hex_6a.Thm_Scott1980_Neighborhood_fixedNbhd_mem
-- name    : Scott1980.Neighborhood.fixedNbhd_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:35.478466+00:00
-- url     : https://prove2.me/theorems/4e6a61b4-0d56-5fad-90e9-5ac859ef4b24
-- title:
--   Neighborhood: fixed Nbhd mem
-- statement:
--   The Neighborhood construction uses the fixed Nbhd mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L73-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L73-L74

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.fixedNbhd_mem {a : ApproximableMap E E} {X : Set α} :
    (fixedNbhd a).mem X ↔ E.mem X ∧ a.rel X X := by sorry
