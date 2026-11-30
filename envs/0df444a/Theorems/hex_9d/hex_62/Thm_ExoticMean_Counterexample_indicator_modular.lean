-- Prove2me | Theorems.hex_9d.hex_62.Thm_ExoticMean_Counterexample_indicator_modular
-- name    : ExoticMean.Counterexample.indicator_modular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:19:59.99542+00:00
-- url     : https://prove2.me/theorems/9d62758d-f1bc-52f6-8210-a2d8d3d008a8
-- title:
--   Counterexample: indicator modular
-- statement:
--   The Counterexample construction uses the indicator modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L368-L387
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L368-L387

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

theorem ExoticMean.Counterexample.indicator_modular (F : YoungFunction) {A : Set ℝ}
    (hA : MeasurableSet A) (hAC : A ⊆ cell) (lam : ℝ) :
    modular F 1 (inputIndicator A hA) lam =
      ENNReal.ofReal ((volume A).toReal * F.toFun (1 / lam)) := by sorry
