-- Prove2me | Theorems.hex_86.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverVertexStarPre_union_saturated
-- name    : FiniteGraphFreeGroup.graphCoverVertexStarPre_union_saturated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:06:51.498236+00:00
-- url     : https://prove2.me/theorems/86c9e44c-bbc0-5017-b7af-a503dd501294
-- title:
--   Finite Graph Free Group: graph Cover Vertex Star Pre union saturated
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Vertex Star Pre union saturated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L385-L398
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L385-L398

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

theorem FiniteGraphFreeGroup.graphCoverVertexStarPre_union_saturated {V : Type u}
    [Quiver.{u} V] {root v : V}
    {x y : graphRealizationPre (graphCoverVertex root)}
    (h : Relation.EqvGen
      (graphRealizationGenerator (V := graphCoverVertex root)) x y) :
    ((x ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) ↔
      y ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) := by sorry
