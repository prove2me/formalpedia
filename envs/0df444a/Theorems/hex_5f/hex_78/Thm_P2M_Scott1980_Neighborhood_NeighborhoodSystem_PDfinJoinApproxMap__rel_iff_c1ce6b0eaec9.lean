-- Prove2me | Theorems.hex_5f.hex_78.Thm_P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_iff_c1ce6b0eaec9
-- name    : P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_iff_c1ce6b0eaec9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:23.576019+00:00
-- url     : https://prove2.me/theorems/5f789a3c-e744-53c6-828b-b1ef7a249174
-- title:
--   P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel iff c1ce6b0eaec9: P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel iff c1ce6b0eaec9
-- statement:
--   **Proposition 7.12 — binary join reduces to two singleton tests.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L254-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L254-L256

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
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
variable (P : ComputablePresentation V)

theorem P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_iff_c1ce6b0eaec9 {X Y : Set α} (_hX : V.mem X) (_hY : V.mem Y) {W : Set (Set α)} :
    (PDfinJoinApproxMap₂ (V := V)).rel X Y W ↔
      (PDsingletonApproxMap (V := V)).rel X W ∧ (PDsingletonApproxMap (V := V)).rel Y W := by sorry

alias «Scott1980».«Neighborhood».«NeighborhoodSystem».«PDfinJoinApproxMap₂_rel_iff» := P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_iff_c1ce6b0eaec9
