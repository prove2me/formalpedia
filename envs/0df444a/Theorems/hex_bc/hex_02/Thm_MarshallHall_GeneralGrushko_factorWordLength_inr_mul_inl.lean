-- Prove2me | Theorems.hex_bc.hex_02.Thm_MarshallHall_GeneralGrushko_factorWordLength_inr_mul_inl
-- name    : MarshallHall.GeneralGrushko.factorWordLength_inr_mul_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:12:30.845966+00:00
-- url     : https://prove2.me/theorems/bc0272ee-cee3-56f6-8e6c-4dcb2a37aaf7
-- title:
--   General Grushko: factor Word Length inr mul inl
-- statement:
--   The General Grushko construction uses the factor Word Length inr mul inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L819-L835
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L819-L835

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordLength_inr_mul_inl (h : H) (g : G)
    (hh : h ≠ 1) (hg : g ≠ 1) :
    factorWordLength (inr h * inl g) = 2 := by sorry
