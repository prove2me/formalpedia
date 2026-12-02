-- Prove2me | Theorems.hex_9b.hex_0c.Thm_MarshallHall_repr_subsetBasisEquiv
-- name    : MarshallHall.repr_subsetBasisEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:05.606805+00:00
-- url     : https://prove2.me/theorems/9b0c2452-0ac8-581f-93ed-899a3acfd09b
-- title:
--   Marshall Hall: repr subset Basis Equiv
-- statement:
--   The Marshall Hall construction uses the repr subset Basis Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L193-L206
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L193-L206

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.repr_subsetBasisEquiv {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (h : generatedByBasis B Y) :
    FreeGroup.map (fun y : Y => (y : X)) (subsetBasisEquiv B Y h) = B.repr (h : K) := by sorry
