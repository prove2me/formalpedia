-- Prove2me | Theorems.hex_c1.hex_3e.Thm_MarshallHall_rank_freeGroup_finite
-- name    : MarshallHall.rank_freeGroup_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:02.279968+00:00
-- url     : https://prove2.me/theorems/c13e9bb1-79cb-5334-b35c-0b87288e92ec
-- title:
--   Marshall Hall: rank free Group finite
-- statement:
--   The Marshall Hall construction uses the rank free Group finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L161-L218
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Grushko.lean#L161-L218

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.rank_freeGroup_finite (α : Type u) [Fintype α] :
    Group.rank (FreeGroup α) = Fintype.card α := by sorry
