-- Prove2me | Theorems.hex_c4.hex_ac.Thm_Renaud2019_Parisian_Bridges_measurableENNRealExtendSubtype
-- name    : Renaud2019.Parisian.Bridges.measurableENNRealExtendSubtype
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:23.068186+00:00
-- url     : https://prove2.me/theorems/c4ac839d-05bf-5b84-aebc-1864063ce6a8
-- title:
--   Extend measurable nonnegative functions from an arbitrary subtype
-- statement:
--   Use the measurable nonnegative function induction theorem to extend indicators, sums, and increasing suprema.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- A nonnegative extended-real measurable functional on an arbitrary
induced-measurable subtype extends to the full ambient measurable space.
The subtype need not itself be a measurable set. -/

theorem Renaud2019.Parisian.Bridges.measurableENNRealExtendSubtype {α : Type*} [m : MeasurableSpace α] (A : Set α)
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ x : A, g x.1 = f x := by sorry
