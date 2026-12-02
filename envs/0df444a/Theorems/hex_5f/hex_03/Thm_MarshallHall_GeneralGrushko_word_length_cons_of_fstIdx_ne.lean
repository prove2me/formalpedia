-- Prove2me | Theorems.hex_5f.hex_03.Thm_MarshallHall_GeneralGrushko_word_length_cons_of_fstIdx_ne
-- name    : MarshallHall.GeneralGrushko.word_length_cons_of_fstIdx_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:11:53.471102+00:00
-- url     : https://prove2.me/theorems/5f03cb23-4493-501c-9930-ee5ba2a08ec7
-- title:
--   General Grushko: word length cons of fst Idx ne
-- statement:
--   The General Grushko construction uses the word length cons of fst Idx ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L533-L542
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L533-L542

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_length_cons_of_fstIdx_ne {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H))
    (hidx : (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).fstIdx ≠ some b)
    (ha : a ≠ 1) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)).toList.length =
      (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x).toList.length + 1 := by sorry
