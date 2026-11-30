-- Prove2me | Theorems.hex_b1.hex_aa.Thm_ExoticMean_Counterexample_indicator_inHeart
-- name    : ExoticMean.Counterexample.indicator_inHeart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:21.129142+00:00
-- url     : https://prove2.me/theorems/b1aa826f-5375-5030-bb8b-a71a9fcff227
-- title:
--   Counterexample: indicator in Heart
-- statement:
--   The Counterexample construction uses the indicator in Heart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L389-L394
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L389-L394

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization

theorem ExoticMean.Counterexample.indicator_inHeart (F : YoungFunction) {A : Set ℝ}
    (hA : MeasurableSet A) (hAC : A ⊆ cell) :
    InHeart F 1 (inputIndicator A hA) := by sorry
