-- Prove2me | Theorems.hex_d1.hex_23.Thm_ShiftExample_norm_inputPhi_le
-- name    : ShiftExample.norm_inputPhi_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:17.164454+00:00
-- url     : https://prove2.me/theorems/d1232931-610b-5c45-bdb8-35858930b49c
-- title:
--   Shift Example: norm input Phi le
-- statement:
--   The Shift Example construction uses the norm input Phi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L492-L493
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L492-L493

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

theorem ShiftExample.norm_inputPhi_le (t : ℝ) : ‖inputPhi p t‖ ≤ 1 := by sorry
