-- Prove2me | Theorems.hex_ac.hex_8b.Thm_MarshallHall_repr_subsetBasisHom
-- name    : MarshallHall.repr_subsetBasisHom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:05.649127+00:00
-- url     : https://prove2.me/theorems/ac8b52a5-f309-552c-a7ba-bdd05ddc97b6
-- title:
--   Marshall Hall: repr subset Basis Hom
-- statement:
--   The Marshall Hall construction uses the repr subset Basis Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L171-L191
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FreeFactor.lean#L171-L191

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Logic.Equiv.Set
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.repr_subsetBasisHom {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (w : FreeGroup Y) :
    B.repr ((subsetBasisHom B Y w : generatedByBasis B Y) : K) =
      FreeGroup.map (fun y : Y => (y : X)) w := by sorry
