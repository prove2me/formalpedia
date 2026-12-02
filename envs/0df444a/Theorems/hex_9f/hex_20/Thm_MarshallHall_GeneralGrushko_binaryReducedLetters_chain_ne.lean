-- Prove2me | Theorems.hex_9f.hex_20.Thm_MarshallHall_GeneralGrushko_binaryReducedLetters_chain_ne
-- name    : MarshallHall.GeneralGrushko.binaryReducedLetters_chain_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:11:24.189295+00:00
-- url     : https://prove2.me/theorems/9f20771a-47c7-5f4b-aebe-fc76065b1870
-- title:
--   General Grushko: binary Reduced Letters chain ne
-- statement:
--   The General Grushko construction uses the binary Reduced Letters chain ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L428-L436
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L428-L436

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedLetters_chain_ne (x : G ∗ H) :
    (binaryReducedLetters (G := G) (H := H) x).IsChain
      (fun a b => binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b) := by sorry
