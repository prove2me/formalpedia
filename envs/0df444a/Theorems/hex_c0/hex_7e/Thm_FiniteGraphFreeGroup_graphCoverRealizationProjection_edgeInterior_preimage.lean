-- Prove2me | Theorems.hex_c0.hex_7e.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_preimage
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:26.234154+00:00
-- url     : https://prove2.me/theorems/c07e0aba-7206-5164-b417-5482bf1b06e2
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection edge Interior preimage
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection edge Interior preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1510-L1577
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1510-L1577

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_preimage
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} (e : Quiver.Total V) :
    graphCoverRealizationProjection root ⁻¹' graphEdgeInterior e =
      ⋃ d : graphCoverEdgeOver root e, graphEdgeInterior d.1 := by sorry
