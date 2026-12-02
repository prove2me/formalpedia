-- Prove2me | Theorems.hex_58.hex_01.Thm_MarshallHall_GeneralGrushko_word_length_mul_left_le
-- name    : MarshallHall.GeneralGrushko.word_length_mul_left_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:31.36678+00:00
-- url     : https://prove2.me/theorems/5801b671-993c-53bc-9c5f-211f6f0d65b1
-- title:
--   General Grushko: word length mul left le
-- statement:
--   The General Grushko construction uses the word length mul left le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L223-L254
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L223-L254

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_length_mul_left_le {b : Bool} (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H)) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
      (Monoid.CoprodI.of a * x)).toList.length ≤
      (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).toList.length + 1 := by sorry
