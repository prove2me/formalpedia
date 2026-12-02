-- Prove2me | Theorems.hex_7c.hex_a9.Thm_MarshallHall_GeneralGrushko_factorWordProd_flatten
-- name    : MarshallHall.GeneralGrushko.factorWordProd_flatten
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:45.286233+00:00
-- url     : https://prove2.me/theorems/7ca9ba8e-4fe5-5770-97dd-59f6fcde8e86
-- title:
--   General Grushko: factor Word Prod flatten
-- statement:
--   The General Grushko construction uses the factor Word Prod flatten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L191-L198
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L191-L198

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

theorem MarshallHall.GeneralGrushko.factorWordProd_flatten (l : List (List (Sum G H))) :
    factorWordProd (G := G) (H := H) l.flatten =
      (l.map (factorWordProd (G := G) (H := H))).prod := by sorry
