-- Prove2me | Theorems.hex_ba.hex_d6.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_open_iff
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_open_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:23.743689+00:00
-- url     : https://prove2.me/theorems/bad6af90-f0be-5b8e-8d11-e78357c331e4
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection edge Interior open iff
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection edge Interior open iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1393-L1508
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1393-L1508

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_open_iff
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} {e : Quiver.Total V}
    (d : graphCoverEdgeOver root e)
    {W : Set (graphRealization V)} (hW : W ⊆ graphEdgeInterior e) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩
        graphEdgeInterior d.1) := by sorry
