-- Prove2me | Theorems.hex_ba.hex_af.Thm_MarshallHall_GeneralGrushko_binaryRunTag_index
-- name    : MarshallHall.GeneralGrushko.binaryRunTag_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:41.053754+00:00
-- url     : https://prove2.me/theorems/baafb4cd-f556-5085-85f2-dc3b06d603c5
-- title:
--   General Grushko: binary Run Tag index
-- statement:
--   The General Grushko construction uses the binary Run Tag index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L148-L160
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L148-L160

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

theorem MarshallHall.GeneralGrushko.binaryRunTag_index {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    binarySumIndex (G := G) (H := H) (binaryRunTag v hv) =
      binarySumIndex (G := G) (H := H) (v.head hv) := by sorry
