-- Prove2me | Theorems.hex_7e.hex_80.Thm_ShiftExample_norm_Phi_eq_one
-- name    : ShiftExample.norm_Phi_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:19.601135+00:00
-- url     : https://prove2.me/theorems/7e80c078-4524-50ee-b1ee-032c1889698e
-- title:
--   Shift Example: norm Phi eq one
-- statement:
--   `κ(t) = ‖Φ t‖ = 1` for all `t > 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L509-L510
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L509-L510

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}

theorem ShiftExample.norm_Phi_eq_one (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) : ‖(shiftSystem hp).Φ t‖ = 1 := by sorry
