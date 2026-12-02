-- Prove2me | Theorems.hex_c8.hex_de.Thm_MarshallHall_GeneralGrushko_binaryReducedLetters_length
-- name    : MarshallHall.GeneralGrushko.binaryReducedLetters_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:58.938019+00:00
-- url     : https://prove2.me/theorems/c8de5584-c10b-5831-bd5c-24ee6ea0d27e
-- title:
--   General Grushko: binary Reduced Letters length
-- statement:
--   The General Grushko construction uses the binary Reduced Letters length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L258-L261
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L258-L261

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedLetters_length (x : G ∗ H) :
    (binaryReducedLetters (G := G) (H := H) x).length = factorWordLength x := by sorry
