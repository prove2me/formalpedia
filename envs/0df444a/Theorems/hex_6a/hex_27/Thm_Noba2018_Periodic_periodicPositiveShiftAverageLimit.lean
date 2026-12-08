-- Prove2me | Theorems.hex_6a.hex_27.Thm_Noba2018_Periodic_periodicPositiveShiftAverageLimit
-- name    : Noba2018.Periodic.periodicPositiveShiftAverageLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:23:21.926317+00:00
-- url     : https://prove2.me/theorems/6a279fe0-7783-560c-8b9d-bf722b56be07
-- title:
--   Pointwise Limit of Positive Shift Averages
-- statement:
--   The positive shrinking support and right-side continuity give the exact value at every nonnegative reserve, including zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.periodicPositiveShiftAverageLimit (f : ℝ → ℝ) (hf : Measurable f) (hC : ContinuousOn f (Ici 0))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (μ : ℕ → Measure ℝ) (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hμ : ∀ n, ∀ᵐ s ∂μ n, s ∈ Icc (ε n) (2*ε n))
    (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => ∫ s, f (x+s) ∂μ n) atTop (𝓝 (f x)) := by sorry
