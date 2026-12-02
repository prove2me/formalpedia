-- Prove2me | Theorems.hex_53.hex_5f.Thm_FiniteGraphFreeGroup_graphEdgeInteriorPre_saturated
-- name    : FiniteGraphFreeGroup.graphEdgeInteriorPre_saturated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:28.144195+00:00
-- url     : https://prove2.me/theorems/535f435d-54b7-5e45-b816-f3bed86bb861
-- title:
--   Finite Graph Free Group: graph Edge Interior Pre saturated
-- statement:
--   The Finite Graph Free Group construction uses the graph Edge Interior Pre saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L159-L168
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L159-L168

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphEdgeInteriorPre_saturated {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    (x ∈ graphEdgeInteriorPre e ↔ y ∈ graphEdgeInteriorPre e) := by sorry
