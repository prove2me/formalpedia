-- Prove2me | Theorems.hex_b3.hex_75.Thm_MarshallHall_GeneralGrushko_binaryRuns_isChain
-- name    : MarshallHall.GeneralGrushko.binaryRuns_isChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:29.877692+00:00
-- url     : https://prove2.me/theorems/b3759cf2-30e5-5b13-a524-566395cd2f0b
-- title:
--   General Grushko: binary Runs is Chain
-- statement:
--   The General Grushko construction uses the binary Runs is Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L39-L45
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L39-L45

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

theorem MarshallHall.GeneralGrushko.binaryRuns_isChain {u : List (Sum G H)}
    {v : List (Sum G H)} (hv : v ∈ binaryRuns (G := G) (H := H) u) :
    v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b) := by sorry
