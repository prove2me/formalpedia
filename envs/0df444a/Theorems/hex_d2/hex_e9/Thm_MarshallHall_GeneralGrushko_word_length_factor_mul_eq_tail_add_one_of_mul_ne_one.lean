-- Prove2me | Theorems.hex_d2.hex_e9.Thm_MarshallHall_GeneralGrushko_word_length_factor_mul_eq_tail_add_one_of_mul_ne_one
-- name    : MarshallHall.GeneralGrushko.word_length_factor_mul_eq_tail_add_one_of_mul_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:12:09.405174+00:00
-- url     : https://prove2.me/theorems/d2e9baa4-2f28-530c-b002-ef5ecf7791ba
-- title:
--   General Grushko: word length factor mul eq tail add one of mul ne one
-- statement:
--   The General Grushko construction uses the word length factor mul eq tail add one of mul ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L635-L645
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L635-L645

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.word_length_factor_mul_eq_tail_add_one_of_mul_ne_one {b : Bool}
    (a : binaryFamily G H b)
    (x : binaryIndexedProduct (G := G) (H := H))
    (h : a * (Monoid.CoprodI.Word.equivPair b
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).head ≠ 1) :
    (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)
        (Monoid.CoprodI.of a * x)).toList.length =
      (Monoid.CoprodI.Word.equivPair b
        (Monoid.CoprodI.Word.equiv (M := binaryFamily G H) x)).tail.toList.length + 1 := by sorry
