-- Prove2me | Theorems.hex_4c.hex_f2.Thm_MarshallHall_spanningTreeBasis_apply
-- name    : MarshallHall.spanningTreeBasis_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:06:49.520271+00:00
-- url     : https://prove2.me/theorems/4cf2e0c4-b719-5b84-bb79-445526f08f53
-- title:
--   Marshall Hall: spanning Tree Basis apply
-- statement:
--   The Marshall Hall construction uses the spanning Tree Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GraphBasis.lean#L147-L159
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GraphBasis.lean#L147-L159

import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic
import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u

theorem MarshallHall.spanningTreeBasis_apply {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)))
    [Arborescence T]
    (e : ((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ :
      Set (Quiver.Total (IsFreeGroupoid.Generators G)))) :
    (spanningTreeBasis T) e = IsFreeGroupoid.SpanningTree.loopOfHom T
      (IsFreeGroupoid.of e.val.hom) := by sorry
