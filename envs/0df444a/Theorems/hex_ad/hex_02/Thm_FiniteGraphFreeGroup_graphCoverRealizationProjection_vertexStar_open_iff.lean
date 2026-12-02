-- Prove2me | Theorems.hex_ad.hex_02.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_open_iff
-- name    : FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_open_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:07:12.472867+00:00
-- url     : https://prove2.me/theorems/ad0279d2-067a-53c6-8021-7ecc48b43f4b
-- title:
--   Finite Graph Free Group: graph Cover Realization Projection vertex Star open iff
-- statement:
--   The Finite Graph Free Group construction uses the graph Cover Realization Projection vertex Star open iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1074-L1275
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L1074-L1275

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

theorem FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_open_iff
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root v : V} (x : graphCoverVertexOver root v)
    {W : Set (graphRealization V)} (hW : W ⊆ graphVertexStar v) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩ graphVertexStar x.1) := by sorry
