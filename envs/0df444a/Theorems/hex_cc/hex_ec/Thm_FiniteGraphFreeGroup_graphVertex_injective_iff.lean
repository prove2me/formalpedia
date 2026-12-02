-- Prove2me | Theorems.hex_cc.hex_ec.Thm_FiniteGraphFreeGroup_graphVertex_injective_iff
-- name    : FiniteGraphFreeGroup.graphVertex_injective_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:06.698907+00:00
-- url     : https://prove2.me/theorems/ccecfe6a-7e58-5cf6-8efd-71f548ffb11e
-- title:
--   Finite Graph Free Group: graph Vertex injective iff
-- statement:
--   The Finite Graph Free Group construction uses the graph Vertex injective iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L421-L423
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L421-L423

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.graphVertex_injective_iff {V : Type u} [Quiver.{u} V]
    {v w : V} : graphVertex v = graphVertex w ↔ v = w := by sorry
