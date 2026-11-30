-- Prove2me | Theorems.hex_cb.hex_80.Thm_ExoticMean_Counterexample_not_EF_of_smallIndicators
-- name    : ExoticMean.Counterexample.not_EF_of_smallIndicators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:24.318794+00:00
-- url     : https://prove2.me/theorems/cb80f9d6-beff-599c-b5e0-d38b00d2d7b6
-- title:
--   Counterexample: not EF of small Indicators
-- statement:
--   The Counterexample construction uses the not EF of small Indicators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L421-L450
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L421-L450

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

theorem ExoticMean.Counterexample.not_EF_of_smallIndicators (S : ScalarSystem)
    (hsmall : SmallIndicators S) (F : YoungFunction) : ¬ EFAdmissible S F := by sorry
