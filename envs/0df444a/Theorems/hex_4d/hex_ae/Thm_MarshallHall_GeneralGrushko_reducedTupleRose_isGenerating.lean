-- Prove2me | Theorems.hex_4d.hex_ae.Thm_MarshallHall_GeneralGrushko_reducedTupleRose_isGenerating
-- name    : MarshallHall.GeneralGrushko.reducedTupleRose_isGenerating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:59.20454+00:00
-- url     : https://prove2.me/theorems/4dae16c2-4bc6-5c61-be4d-8f6a24bab3f5
-- title:
--   General Grushko: reduced Tuple Rose is Generating
-- statement:
--   The General Grushko construction uses the reduced Tuple Rose is Generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L275-L280
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L275-L280

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.reducedTupleRose_isGenerating {n : ℕ} (x : Fin n → G ∗ H)
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    (reducedTupleRose x).IsGenerating := by sorry
