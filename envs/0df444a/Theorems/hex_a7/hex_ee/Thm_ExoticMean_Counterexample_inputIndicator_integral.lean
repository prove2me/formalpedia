-- Prove2me | Theorems.hex_a7.hex_ee.Thm_ExoticMean_Counterexample_inputIndicator_integral
-- name    : ExoticMean.Counterexample.inputIndicator_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:06.246237+00:00
-- url     : https://prove2.me/theorems/a7eeaca1-88fc-5a4f-a249-bf5a88513d4b
-- title:
--   Counterexample: input Indicator integral
-- statement:
--   The Counterexample construction uses the input Indicator integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L81-L86
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L81-L86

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

theorem ExoticMean.Counterexample.inputIndicator_integral {A : Set ℝ} (hA : MeasurableSet A) (hAC : A ⊆ cell) :
    (∫ r in cell, inputIndicator A hA r) = (volume A).toReal := by sorry
