-- Prove2me | Theorems.hex_70.hex_21.Thm_ExoticMean_Periodization_finite_shifts
-- name    : ExoticMean.Periodization.finite_shifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:18.218568+00:00
-- url     : https://prove2.me/theorems/7021bc8f-b857-470b-b95a-bd036b9f0e99
-- title:
--   Periodization: finite shifts
-- statement:
--   The Periodization construction uses the finite shifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L56-L62
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L56-L62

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

theorem ExoticMean.Periodization.finite_shifts (f : TestFunction) (r : ℝ) :
    Function.HasFiniteSupport (fun k : ℤ => f.val (r + k)) := by sorry
