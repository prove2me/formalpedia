-- Prove2me | Theorems.hex_c5.hex_e8.Thm_FiniteGraphFreeGroup_graphCoverSectionCoordinate_negative
-- name    : FiniteGraphFreeGroup.graphCoverSectionCoordinate_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:11:02.248668+00:00
-- url     : https://prove2.me/theorems/c5e8ee74-8ab6-5bd5-a42f-aae4c34c3f3c
-- title:
--   Finite Graph Free Group: graph Cover Section Coordinate negative
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Section Coordinate negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L951-L955
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L951-L955

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.graphCoverSectionCoordinate_negative {V : Type u} [Quiver.{u} V]
    [WeaklyConnected V] (root : V) (e : Quiver.Total (graphCoverVertex root))
    (h : graphCoverTreeEdgeSign root (graphCoverTreeEdgeChoice root e) = false) :
    graphCoverSectionCoordinate root e = graphRealizationIntervalSymm := by sorry
