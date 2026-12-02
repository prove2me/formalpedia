-- Prove2me | Theorems.hex_90.hex_db.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_isCovering
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_isCovering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:28.925393+00:00
-- url     : https://prove2.me/theorems/90dbc047-3567-5f78-9330-98691f6cea89
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection is Covering
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection is Covering property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1582-L1705
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1582-L1705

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_isCovering
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    (root : V) :
    IsCoveringMap (graphCoverRealizationProjection root) := by sorry
