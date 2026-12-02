-- Prove2me | Theorems.hex_50.hex_75.Thm_FiniteGraphFreeGroup_coverSymPathWord_length
-- name    : FiniteGraphFreeGroup.coverSymPathWord_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:11:02.235519+00:00
-- url     : https://prove2.me/theorems/507527ce-03d0-5d37-a884-01c5c4a6a50b
-- title:
--   Finite Graph Free Group: cover Sym Path Word length
-- statement:
--   The Finite Graph Free Group construction uses the cover Sym Path Word length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L402-L411
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L402-L411

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.coverSymPathWord_length {root : V}
    {a b : Symmetrify (graphCoverVertex root)}
    (p : @Quiver.Path (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b) :
    (coverSymPathWord p).length = p.length := by sorry
