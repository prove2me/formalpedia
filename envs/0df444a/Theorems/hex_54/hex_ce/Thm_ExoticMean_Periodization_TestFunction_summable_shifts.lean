-- Prove2me | Theorems.hex_54.hex_ce.Thm_ExoticMean_Periodization_TestFunction_summable_shifts
-- name    : ExoticMean.Periodization.TestFunction.summable_shifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:00.472194+00:00
-- url     : https://prove2.me/theorems/54ce6841-7a48-5588-83d5-9cf768f8cb56
-- title:
--   Test Function: summable shifts
-- statement:
--   The Test Function construction uses the summable shifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L64-L66
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L64-L66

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

theorem ExoticMean.Periodization.TestFunction.summable_shifts (f : TestFunction) (r : ℝ) :
    Summable (fun k : ℤ => f.val (r + k)) := by sorry
