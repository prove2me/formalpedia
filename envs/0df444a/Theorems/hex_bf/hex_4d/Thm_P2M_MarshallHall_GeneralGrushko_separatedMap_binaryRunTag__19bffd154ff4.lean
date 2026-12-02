-- Prove2me | Theorems.hex_bf.hex_4d.Thm_P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
-- name    : P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:41.085369+00:00
-- url     : https://prove2.me/theorems/bf4d9251-1274-5c53-b12c-6a7d241d26a7
-- title:
--   P2 M Marshall Hall General Grushko separated Map binary Run Tag  19bffd154ff4: P2 M Marshall Hall General Grushko separated Map binary Run Tag  19bffd154ff4
-- statement:
--   The P2 M Marshall Hall General Grushko separated Map binary Run Tag  19bffd154ff4 construction uses the P2 M Marshall Hall General Grushko separated Map binary Run Tag  19bffd154ff4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L184-L189
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L184-L189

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

theorem P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4 {v : List (Sum G H)}
    {u : List (Sum G H)} (hv : v ∈ binaryRuns (G := G) (H := H) u) :
    separatedMap (binaryRunTag' (G := G) (H := H) v) = factorWordProd v := by sorry

alias «MarshallHall».«GeneralGrushko».«separatedMap_binaryRunTag'» := P2M_MarshallHall_GeneralGrushko_separatedMap_binaryRunTag__19bffd154ff4
