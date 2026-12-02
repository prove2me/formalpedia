-- Prove2me | Theorems.hex_83.hex_fd.Thm_MarshallHall_GeneralGrushko_rank_add_le_of_separated_generators
-- name    : MarshallHall.GeneralGrushko.rank_add_le_of_separated_generators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:44.081988+00:00
-- url     : https://prove2.me/theorems/83fd0ca2-6c03-5052-902d-24ef29c4e110
-- title:
--   General Grushko: rank add le of separated generators
-- statement:
--   The General Grushko construction uses the rank add le of separated generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L192-L227
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L192-L227

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko

theorem MarshallHall.GeneralGrushko.rank_add_le_of_separated_generators {n : ℕ} (s : Fin n → Sum G H)
    [Group.FG G] [Group.FG H]
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Group.rank G + Group.rank H ≤ n := by sorry
