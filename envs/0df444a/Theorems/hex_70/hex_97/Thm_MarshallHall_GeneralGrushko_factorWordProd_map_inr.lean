-- Prove2me | Theorems.hex_70.hex_97.Thm_MarshallHall_GeneralGrushko_factorWordProd_map_inr
-- name    : MarshallHall.GeneralGrushko.factorWordProd_map_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:32.776225+00:00
-- url     : https://prove2.me/theorems/70972e6d-a09d-5944-b3a8-a66299a707e1
-- title:
--   General Grushko: factor Word Prod map inr
-- statement:
--   The General Grushko construction uses the factor Word Prod map inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L118-L125
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L118-L125

import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Mathlib.Data.List.SplitBy
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordProd_map_inr (l : List H) :
    factorWordProd (G := G) (H := H) (l.map Sum.inr) = inr l.prod := by sorry
