-- Prove2me | Theorems.hex_48.hex_f5.Thm_FiniteGraphFreeGroup_graphCoverRealizationQuiverPath_is_lift
-- name    : FiniteGraphFreeGroup.graphCoverRealizationQuiverPath_is_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:11:08.051301+00:00
-- url     : https://prove2.me/theorems/48f51285-3e6d-515f-a828-5053e3094981
-- title:
--   Finite Graph Free Group: graph Cover Realization Quiver Path is lift
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Quiver Path is lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L1453-L1462
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L1453-L1462

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
import Theorems.hex_7e.hex_cf.Thm_FiniteGraphFreeGroup_continuous_graphCoverRealizationProjection

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
variable {V : Type u} [Quiver.{u} V] [WeaklyConnected V]

theorem FiniteGraphFreeGroup.graphCoverRealizationQuiverPath_is_lift
    (root : V) {a b : graphCoverVertex root}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (@graphRealizationQuiverPath (graphCoverVertex root)
      (graphCoverQuiver root) a b p).map
        (continuous_graphCoverRealizationProjection root) =
      @graphRealizationQuiverPath V (inferInstance : Quiver V) _ _
        ((graphCoverProjection root).symmetrify.mapPath p) := by sorry
