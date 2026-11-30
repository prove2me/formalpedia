-- Prove2me | Theorems.hex_6a.hex_4e.Thm_ShiftExample_inputPhi_testInput
-- name    : ShiftExample.inputPhi_testInput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:58.900195+00:00
-- url     : https://prove2.me/theorems/6a4eb650-8a5e-553f-a61e-5fae0818d636
-- title:
--   Shift Example: input Phi test Input
-- statement:
--   The Shift Example construction uses the input Phi test Input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L467-L480
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/FinitePNotZeroClass.lean#L467-L480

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

theorem ShiftExample.inputPhi_testInput (t : ℝ) : inputPhi p t (testInput p t) = testOutput p t := by sorry
