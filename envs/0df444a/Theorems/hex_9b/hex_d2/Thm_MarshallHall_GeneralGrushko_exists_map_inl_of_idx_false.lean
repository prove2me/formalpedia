-- Prove2me | Theorems.hex_9b.hex_d2.Thm_MarshallHall_GeneralGrushko_exists_map_inl_of_idx_false
-- name    : MarshallHall.GeneralGrushko.exists_map_inl_of_idx_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:25.792822+00:00
-- url     : https://prove2.me/theorems/9bd22ce7-1997-5724-9619-f1a339eab489
-- title:
--   General Grushko: exists map inl of idx false
-- statement:
--   The General Grushko construction uses the exists map inl of idx false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L73-L89
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFold.lean#L73-L89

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

theorem MarshallHall.GeneralGrushko.exists_map_inl_of_idx_false {v : List (Sum G H)}
    (hv : ∀ a ∈ v, binarySumIndex (G := G) (H := H) a = false) :
    ∃ l : List G, v = l.map Sum.inl := by sorry
