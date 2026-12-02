-- Prove2me | Theorems.hex_bb.hex_4d.Thm_MarshallHall_GeneralGrushko_exists_map_inr_of_idx_true
-- name    : MarshallHall.GeneralGrushko.exists_map_inr_of_idx_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:25.746404+00:00
-- url     : https://prove2.me/theorems/bb4d416e-7fdf-5137-ac51-bee4493fc6f6
-- title:
--   General Grushko: exists map inr of idx true
-- statement:
--   The General Grushko construction uses the exists map inr of idx true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L91-L107
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L91-L107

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

theorem MarshallHall.GeneralGrushko.exists_map_inr_of_idx_true {v : List (Sum G H)}
    (hv : ∀ a ∈ v, binarySumIndex (G := G) (H := H) a = true) :
    ∃ l : List H, v = l.map Sum.inr := by sorry
