-- Prove2me | Theorems.hex_a7.hex_29.Thm_FiniteGraphFreeGroup_graphRealization_isOpen_iff
-- name    : FiniteGraphFreeGroup.graphRealization_isOpen_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:01:34.988644+00:00
-- url     : https://prove2.me/theorems/a7293362-e522-50a0-80ef-ba2f3a5ae719
-- title:
--   Finite Graph Free Group: graph Realization is Open iff
-- statement:
--   The Finite Graph Free Group construction uses the graph Realization is Open iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L127-L130
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Realization.lean#L127-L130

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

theorem FiniteGraphFreeGroup.graphRealization_isOpen_iff {V : Type u} [Quiver.{u} V]
    {s : Set (graphRealization V)} :
    IsOpen s ↔ IsOpen (graphRealizationQuotient ⁻¹' s) := by sorry
