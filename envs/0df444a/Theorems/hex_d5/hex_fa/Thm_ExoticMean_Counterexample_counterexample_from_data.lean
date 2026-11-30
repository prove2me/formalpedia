-- Prove2me | Theorems.hex_d5.hex_fa.Thm_ExoticMean_Counterexample_counterexample_from_data
-- name    : ExoticMean.Counterexample.counterexample_from_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:27.280136+00:00
-- url     : https://prove2.me/theorems/d5fac92f-ae9f-5701-9181-006b07ae8557
-- title:
--   Counterexample: counterexample from data
-- statement:
--   Steps 3–5 of the proof of Proposition 3.3: the system built from `LocalControlData` has
--   properties (i), (ii), (iii), provided the mean vanishes on `vanishingOnDenseOpen`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L466-L476
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L466-L476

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

theorem ExoticMean.Counterexample.counterexample_from_data
    {m : LinftyPer →L[ℝ] ℝ} (D : LocalControlData m)
    (h1 : m one = 1) (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0) :
    (∀ t : ℝ, 0 ≤ t → D.system.T t = ContinuousLinearMap.id ℝ ℝ) ∧
    (∀ t : ℝ, 0 ≤ t → ‖D.system.Φ t‖ = t) ∧
    ¬ HasIntegralRepresentation D.system ∧
    ∀ F : YoungFunction, ¬ EFAdmissible D.system F := by sorry
