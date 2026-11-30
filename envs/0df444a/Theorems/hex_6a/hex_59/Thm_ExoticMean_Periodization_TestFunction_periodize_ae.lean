-- Prove2me | Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae
-- name    : ExoticMean.Periodization.TestFunction.periodize_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:36.418698+00:00
-- url     : https://prove2.me/theorems/6a59d0a4-0163-5b4d-b16e-9b6ab63e1b72
-- title:
--   Test Function: periodize ae
-- statement:
--   The Test Function construction uses the periodize ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L136-L137
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L136-L137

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

theorem ExoticMean.Periodization.TestFunction.periodize_ae (f : TestFunction) : ⇑(periodize f).val =ᵐ[volume] raw f.val := by sorry
