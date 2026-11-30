-- Prove2me | Theorems.hex_6f.hex_4c.Thm_exists_system_norm_Phi_eq_one
-- name    : exists_system_norm_Phi_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:59.082836+00:00
-- url     : https://prove2.me/theorems/6f4c3958-7bbb-5802-9cc6-c76c452434f4
-- title:
--   exists system norm Phi eq one: exists system norm Phi eq one
-- statement:
--   **Proposition 3.1** (`prop:example-finite-p-not-zero-class`). For `p ∈ [1, ∞)`, there
--   exist (real) Banach spaces `X`, `U` and an abstract linear control system `(T, Φ)` with
--   `κ(t) = ‖Φ t‖ = 1` for all `t > 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L536-L542
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L536-L542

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

theorem exists_system_norm_Phi_eq_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U)
      (S : ALCS ℝ X U p), ∀ t : ℝ, 0 < t → ‖S.Φ t‖ = 1 := by sorry
