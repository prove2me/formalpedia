-- Prove2me | Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated
-- name    : FiniteGraphFreeGroup.graphVertexStarPre_saturated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:27.296318+00:00
-- url     : https://prove2.me/theorems/7e9f0a7d-5da1-5cc3-a385-c022e17e4c9b
-- title:
--   Finite Graph Free Group: graph Vertex Star Pre saturated
-- statement:
--   The Finite Graph Free Group construction uses the graph Vertex Star Pre saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L83-L94
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L83-L94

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

theorem FiniteGraphFreeGroup.graphVertexStarPre_saturated {V : Type u} [Quiver.{u} V]
    (v : V) {x y : graphRealizationPre V}
    (h : Relation.EqvGen (graphRealizationGenerator (V := V)) x y) :
    (x ∈ graphVertexStarPre v ↔ y ∈ graphVertexStarPre v) := by sorry
