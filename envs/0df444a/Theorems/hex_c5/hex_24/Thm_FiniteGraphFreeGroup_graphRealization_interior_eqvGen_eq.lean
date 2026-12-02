-- Prove2me | Theorems.hex_c5.hex_24.Thm_FiniteGraphFreeGroup_graphRealization_interior_eqvGen_eq
-- name    : FiniteGraphFreeGroup.graphRealization_interior_eqvGen_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:05:59.960911+00:00
-- url     : https://prove2.me/theorems/c5246967-5b0c-5ad4-9c86-8261f61d0dc0
-- title:
--   Finite Graph Free Group: graph Realization interior eqv Gen eq
-- statement:
--   The Finite Graph Free Group construction uses the graph Realization interior eqv Gen eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L214-L228
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalCover.lean#L214-L228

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

theorem FiniteGraphFreeGroup.graphRealization_interior_eqvGen_eq {V : Type u}
    [Quiver.{u} V] {e e' : Quiver.Total V} {t t' : I}
    (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') (ht1' : t' < 1)
    (h : Relation.EqvGen (graphRealizationGenerator (V := V))
      (Sum.inr ⟨graphDiscreteEdge e, t⟩)
      (Sum.inr ⟨graphDiscreteEdge e', t'⟩)) :
    e = e' ∧ t = t' := by sorry
