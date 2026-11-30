-- Prove2me | Theorems.hex_97.hex_e0.Thm_Scott1980_Neighborhood_Counterexample712C_Vshape_not_mem_empty
-- name    : Scott1980.Neighborhood.Counterexample712C.Vshape_not_mem_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:48:38.908835+00:00
-- url     : https://prove2.me/theorems/97e0ea12-40ce-5540-a66e-27b9cbc94fb5
-- title:
--   Counterexample712 C: Vshape not mem empty
-- statement:
--   `∅` is not a `Vshape`-neighbourhood (each neighbourhood is nonempty).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L428-L432
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L428-L432

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}

theorem Scott1980.Neighborhood.Counterexample712C.Vshape_not_mem_empty : ¬ Vshape.mem (∅ : Set Bool) := by sorry
