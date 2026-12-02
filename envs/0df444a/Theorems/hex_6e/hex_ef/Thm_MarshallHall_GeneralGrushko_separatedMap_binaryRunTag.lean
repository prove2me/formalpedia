-- Prove2me | Theorems.hex_6e.hex_ef.Thm_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag
-- name    : MarshallHall.GeneralGrushko.separatedMap_binaryRunTag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:44.940411+00:00
-- url     : https://prove2.me/theorems/6eefe6ec-8cc1-5c32-b205-36dc7fab5d1a
-- title:
--   General Grushko: separated Map binary Run Tag
-- statement:
--   The General Grushko construction uses the separated Map binary Run Tag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L162-L182
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L162-L182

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

theorem MarshallHall.GeneralGrushko.separatedMap_binaryRunTag {v : List (Sum G H)} (hv : v ≠ [])
    (hc : v.IsChain (fun a b => binarySumIndex (G := G) (H := H) a =
      binarySumIndex (G := G) (H := H) b)) :
    separatedMap (binaryRunTag v hv) = factorWordProd v := by sorry
