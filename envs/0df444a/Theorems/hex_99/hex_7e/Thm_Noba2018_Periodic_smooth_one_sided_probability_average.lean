-- Prove2me | Theorems.hex_99.hex_7e.Thm_Noba2018_Periodic_smooth_one_sided_probability_average
-- name    : Noba2018.Periodic.smooth_one_sided_probability_average
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:23:13.356567+00:00
-- url     : https://prove2.me/theorems/997e9d4d-4a1d-546b-a41b-e66be69c438d
-- title:
--   smooth one sided probability average
-- statement:
--   Build a smooth probability supported on the positive compact shift interval and prove differentiability of its convolution.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
/-- There is a smooth probability average supported strictly to the right of
zero and contained in [ε,2ε]. Its action on any locally integrable f is smooth
on all of ℝ. -/

theorem Noba2018.Periodic.smooth_one_sided_probability_average (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ u ∂μ, u ∈ Icc ε (2*ε)) ∧
      ContDiff ℝ 2 (fun x => ∫ u, f (x+u) ∂μ) := by sorry
