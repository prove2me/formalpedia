-- Prove2me | Theorems.hex_aa.hex_86.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_surjective
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:23.119708+00:00
-- url     : https://prove2.me/theorems/aa86b370-68c9-5feb-bd72-b3ae83153a11
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection edge Interior surjective
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection edge Interior surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1368-L1391
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1368-L1391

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_surjective
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} {e : Quiver.Total V}
    (d : graphCoverEdgeOver root e) :
    Set.SurjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d.1) (graphEdgeInterior e) := by sorry
