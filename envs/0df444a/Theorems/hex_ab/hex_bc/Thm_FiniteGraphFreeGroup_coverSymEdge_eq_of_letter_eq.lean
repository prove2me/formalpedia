-- Prove2me | Theorems.hex_ab.hex_bc.Thm_FiniteGraphFreeGroup_coverSymEdge_eq_of_letter_eq
-- name    : FiniteGraphFreeGroup.coverSymEdge_eq_of_letter_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:11:03.607588+00:00
-- url     : https://prove2.me/theorems/abbc2668-08e4-5413-a818-171b38e6567f
-- title:
--   Finite Graph Free Group: cover Sym Edge eq of letter eq
-- statement:
--   The Finite Graph Free Group construction uses the cover Sym Edge eq of letter eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L238-L274
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/TopologicalComparison.lean#L238-L274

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

theorem FiniteGraphFreeGroup.coverSymEdge_eq_of_letter_eq {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (f : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a c)
    (h : coverSymEdgeLetter e = coverSymEdgeLetter f) : HEq e f := by sorry
