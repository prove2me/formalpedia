-- Prove2me | Theorems.hex_54.hex_9b.Thm_MarshallHall_GeneralGrushko_binaryRuns_boundary
-- name    : MarshallHall.GeneralGrushko.binaryRuns_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:06.743829+00:00
-- url     : https://prove2.me/theorems/549b82b4-449a-59f4-935e-522bcc878a39
-- title:
--   General Grushko: binary Runs boundary
-- statement:
--   The General Grushko construction uses the binary Runs boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L47-L58
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L47-L58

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

theorem MarshallHall.GeneralGrushko.binaryRuns_boundary (u : List (Sum G H)) :
    (binaryRuns (G := G) (H := H) u).IsChain (fun v w =>
      v ∈ binaryRuns (G := G) (H := H) u ∧
      w ∈ binaryRuns (G := G) (H := H) u ∧
      ∃ hv hw, binarySumIndex (G := G) (H := H) (v.getLast hv) ≠
        binarySumIndex (G := G) (H := H) (w.head hw)) := by sorry
