-- Prove2me | Theorems.hex_be.hex_eb.Thm_ExoticMean_Counterexample_LocalControlData_kappa
-- name    : ExoticMean.Counterexample.LocalControlData.kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:18.375937+00:00
-- url     : https://prove2.me/theorems/beeb0e2f-4e0b-5f89-a69c-bd5d3b7fb787
-- title:
--   Local Control Data: kappa
-- statement:
--   Property (i) of Proposition 3.3: `κ(t) = ‖Φ t‖ = t`. The upper bound is `eq:J-bound`;
--   the constant input `1` attains it.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L287-L300
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L287-L300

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

theorem ExoticMean.Counterexample.LocalControlData.kappa (t : ℝ) (ht : 0 ≤ t) : ‖D.system.Φ t‖ = t := by sorry
