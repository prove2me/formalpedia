-- Prove2me | Theorems.hex_71.hex_d5.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_inr_mul_of_fstIdx_ne
-- name    : MarshallHall.GeneralGrushko.binaryReducedWord_inr_mul_of_fstIdx_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:59.813881+00:00
-- url     : https://prove2.me/theorems/71d5758b-230a-54ca-b411-ae88b2b5a9bd
-- title:
--   General Grushko: binary Reduced Word inr mul of fst Idx ne
-- statement:
--   The General Grushko construction uses the binary Reduced Word inr mul of fst Idx ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L475-L492
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L475-L492

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedWord_inr_mul_of_fstIdx_ne (h : H) (x : G ∗ H)
    (hidx : (binaryReducedWord (G := G) (H := H) x).fstIdx ≠ some true)
    (hh : h ≠ 1) :
    binaryReducedWord (G := G) (H := H) (inr h * x) =
      Monoid.CoprodI.Word.cons h (binaryReducedWord x) hidx hh := by sorry
