-- Prove2me | Theorems.hex_75.hex_46.Thm_ExoticMean_Periodization_periodize_add
-- name    : ExoticMean.Periodization.periodize_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:36.50938+00:00
-- url     : https://prove2.me/theorems/75466fdc-bbcc-52fc-bdfa-e9b79c52649d
-- title:
--   Periodization: periodize add
-- statement:
--   The Periodization construction uses the periodize add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L147-L158
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L147-L158

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization

theorem ExoticMean.Periodization.periodize_add (f g h : TestFunction)
    (heq : f.val =ᵐ[volume] fun r => g.val r + h.val r) :
    periodize f = periodize g + periodize h := by sorry
