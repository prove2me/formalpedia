-- Prove2me | Theorems.hex_65.hex_77.Thm_P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_PD_989116f82635
-- name    : P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_PD_989116f82635
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:05:44.014529+00:00
-- url     : https://prove2.me/theorems/6577cd12-0c09-4f5a-9bd7-f1bd9c1b2a3f
-- title:
--   P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel PD 989116f82635: P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel PD 989116f82635
-- statement:
--   The P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel PD 989116f82635 construction uses the P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  rel PD 989116f82635 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L258-L269
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L258-L269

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

theorem P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_PD_989116f82635 {X Y : Set α} (hX : V.mem X) (hY : V.mem Y) {W : Set (Set α)} :
    (PDfinJoinApproxMap₂ (V := V)).rel X Y W ↔
      (V.PDfinJoin 2 ![V.principal hX, V.principal hY]).mem W := by sorry

alias «Scott1980».«Neighborhood».«NeighborhoodSystem».«PDfinJoinApproxMap₂_rel_PD» := P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__rel_PD_989116f82635
