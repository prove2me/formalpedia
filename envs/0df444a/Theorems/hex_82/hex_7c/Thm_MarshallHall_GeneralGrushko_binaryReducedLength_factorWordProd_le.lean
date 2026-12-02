-- Prove2me | Theorems.hex_82.hex_7c.Thm_MarshallHall_GeneralGrushko_binaryReducedLength_factorWordProd_le
-- name    : MarshallHall.GeneralGrushko.binaryReducedLength_factorWordProd_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:42.559527+00:00
-- url     : https://prove2.me/theorems/827c1e43-8e39-5ecc-9729-485b70f421ca
-- title:
--   General Grushko: binary Reduced Length factor Word Prod le
-- statement:
--   The General Grushko construction uses the binary Reduced Length factor Word Prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L264-L300
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L264-L300

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.binaryReducedLength_factorWordProd_le (u : List (Sum G H)) :
    binaryReducedLength (G := G) (H := H) (factorWordProd u) ≤ u.length := by sorry
