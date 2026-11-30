-- Prove2me | Theorems.hex_8d.hex_89.Thm_ExoticMean_Counterexample_LocalControlData_system_T
-- name    : ExoticMean.Counterexample.LocalControlData.system_T
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:06.283246+00:00
-- url     : https://prove2.me/theorems/8d894c76-4e2a-538c-bc47-428579f88542
-- title:
--   Local Control Data: system T
-- statement:
--   The Local Control Data construction uses the system T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L283-L283
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L283-L283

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
open ExoticMean.Counterexample.LocalControlData
variable {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)

theorem ExoticMean.Counterexample.LocalControlData.system_T (t : ℝ) : D.system.T t = ContinuousLinearMap.id ℝ ℝ := by sorry
