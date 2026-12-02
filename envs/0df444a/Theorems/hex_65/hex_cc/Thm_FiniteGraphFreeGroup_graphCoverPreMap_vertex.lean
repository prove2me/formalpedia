-- Prove2me | Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
-- name    : FiniteGraphFreeGroup.graphCoverPreMap_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:15.40397+00:00
-- url     : https://prove2.me/theorems/65cc465a-4095-5b0f-acb2-845d6924bee5
-- title:
--   Finite Graph Free Group: graph Cover Pre Map vertex
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Pre Map vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L448-L452
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L448-L452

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

theorem FiniteGraphFreeGroup.graphCoverPreMap_vertex {V : Type u} [Quiver.{u} V]
    (root : V) (x : graphCoverVertex root) :
    graphRealizationPreMap (graphCoverProjection root)
        (Sum.inl (graphDiscreteVertex x)) =
      Sum.inl (graphDiscreteVertex x.1) := by sorry

attribute [defeq] FiniteGraphFreeGroup.graphCoverPreMap_vertex
