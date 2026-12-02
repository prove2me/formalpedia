-- Prove2me | Theorems.hex_64.hex_cb.Thm_MarshallHall_GeneralGrushko_binaryLetterToIndexed_map_prod
-- name    : MarshallHall.GeneralGrushko.binaryLetterToIndexed_map_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:43.282759+00:00
-- url     : https://prove2.me/theorems/64cb2b8b-023c-5625-8e19-f0ff74b8785f
-- title:
--   General Grushko: binary Letter To Indexed map prod
-- statement:
--   The General Grushko construction uses the binary Letter To Indexed map prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L316-L324
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L316-L324

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryLetterToIndexed_map_prod
    (l : List (Sigma (binaryFamily G H))) :
    ((l.map binarySigmaToSum).map (binaryLetterToIndexed (G := G) (H := H))).prod =
      (l.map (fun z => Monoid.CoprodI.of z.2)).prod := by sorry
