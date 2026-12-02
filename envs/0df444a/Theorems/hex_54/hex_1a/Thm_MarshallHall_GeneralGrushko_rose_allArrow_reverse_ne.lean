-- Prove2me | Theorems.hex_54.hex_1a.Thm_MarshallHall_GeneralGrushko_rose_allArrow_reverse_ne
-- name    : MarshallHall.GeneralGrushko.rose_allArrow_reverse_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:56.140152+00:00
-- url     : https://prove2.me/theorems/541a3947-5e03-52a5-81d7-6908f1487c93
-- title:
--   General Grushko: rose all Arrow reverse ne
-- statement:
--   The General Grushko construction uses the rose all Arrow reverse ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L118-L144
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L118-L144

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.rose_allArrow_reverse_ne {n : ℕ}
    (w : Fin n → List (Sum G H))
    (e : AllArrow (V := RoseVertex w)) :
    allArrowReverse e ≠ e := by sorry
