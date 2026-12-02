-- Prove2me | Theorems.hex_d3.hex_69.Thm_MarshallHall_GeneralGrushko_binaryRunTags_chain
-- name    : MarshallHall.GeneralGrushko.binaryRunTags_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:46.147137+00:00
-- url     : https://prove2.me/theorems/d3691267-a22e-5f06-bf37-ee367cb1f647
-- title:
--   General Grushko: binary Run Tags chain
-- statement:
--   The General Grushko construction uses the binary Run Tags chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L203-L216
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L203-L216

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

theorem MarshallHall.GeneralGrushko.binaryRunTags_chain (u : List (Sum G H)) :
    (binaryRunTags (G := G) (H := H) u).IsChain
      (fun a b => binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b) := by sorry
