-- Prove2me | Theorems.hex_a2.hex_c5.Thm_P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e
-- name    : P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:41.318908+00:00
-- url     : https://prove2.me/theorems/a2c5c7bf-449d-5ce1-8add-c53a5e450e1b
-- title:
--   P2 M Marshall Hall General Grushko binary Run Tag  eq 2209c089c60e: P2 M Marshall Hall General Grushko binary Run Tag  eq 2209c089c60e
-- statement:
--   The P2 M Marshall Hall General Grushko binary Run Tag  eq 2209c089c60e construction uses the P2 M Marshall Hall General Grushko binary Run Tag  eq 2209c089c60e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L144-L146
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L144-L146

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

theorem P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e (v : List (Sum G H)) (hv : v ≠ []) :
    binaryRunTag' (G := G) (H := H) v = binaryRunTag v hv := by sorry

alias «MarshallHall».«GeneralGrushko».«binaryRunTag'_eq» := P2M_MarshallHall_GeneralGrushko_binaryRunTag__eq_2209c089c60e
