-- Prove2me | Theorems.hex_62.hex_6e.Thm_MarshallHall_GeneralGrushko_roseMarkedGraph_read
-- name    : MarshallHall.GeneralGrushko.roseMarkedGraph_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:14.718587+00:00
-- url     : https://prove2.me/theorems/626ee99f-3e6b-5d02-b8e0-4224e9031391
-- title:
--   General Grushko: rose Marked Graph read
-- statement:
--   The General Grushko construction uses the rose Marked Graph read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L234-L237
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L234-L237

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.roseMarkedGraph_read {n : ℕ} (w : Fin n → List (Sum G H)) :
    (roseMarkedGraph w).read = factorWordProd ∘ w := by sorry
