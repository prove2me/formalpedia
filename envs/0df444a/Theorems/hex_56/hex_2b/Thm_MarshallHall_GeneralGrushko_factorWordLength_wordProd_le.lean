-- Prove2me | Theorems.hex_56.hex_2b.Thm_MarshallHall_GeneralGrushko_factorWordLength_wordProd_le
-- name    : MarshallHall.GeneralGrushko.factorWordLength_wordProd_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:56:56.157315+00:00
-- url     : https://prove2.me/theorems/562b0147-beb3-5235-87d8-f7d6e3256983
-- title:
--   General Grushko: factor Word Length word Prod le
-- statement:
--   The General Grushko construction uses the factor Word Length word Prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L491-L494
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean#L491-L494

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

theorem MarshallHall.GeneralGrushko.factorWordLength_wordProd_le (u : List (Sum G H)) :
    factorWordLength (factorWordProd u) ≤ u.length := by sorry
