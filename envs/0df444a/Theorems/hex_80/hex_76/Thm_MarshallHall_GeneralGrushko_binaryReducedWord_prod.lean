-- Prove2me | Theorems.hex_80.hex_76.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_prod
-- name    : MarshallHall.GeneralGrushko.binaryReducedWord_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:20.711182+00:00
-- url     : https://prove2.me/theorems/8076ddd4-8430-5f88-b526-7d8bb351a5ce
-- title:
--   General Grushko: binary Reduced Word prod
-- statement:
--   The General Grushko construction uses the binary Reduced Word prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L139-L147
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L139-L147

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedWord_prod (x : G ∗ H) :
    Monoid.CoprodI.Word.prod (binaryReducedWord (G := G) (H := H) x) =
      binaryToIndexed x := by sorry
