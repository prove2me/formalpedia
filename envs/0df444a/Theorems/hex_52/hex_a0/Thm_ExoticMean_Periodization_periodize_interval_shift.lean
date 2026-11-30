-- Prove2me | Theorems.hex_52.hex_a0.Thm_ExoticMean_Periodization_periodize_interval_shift
-- name    : ExoticMean.Periodization.periodize_interval_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:10.648922+00:00
-- url     : https://prove2.me/theorems/52a045e9-0633-5f7c-9ff8-a5af2bfff627
-- title:
--   Periodization: periodize interval shift
-- statement:
--   The Periodization construction uses the periodize interval shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L254-L264
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/Periodization.lean#L254-L264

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

theorem ExoticMean.Periodization.periodize_interval_shift (a b : ℝ) :
    periodize (interval a b 1) = translate a (periodize (interval 0 (b - a) 1)) := by sorry
