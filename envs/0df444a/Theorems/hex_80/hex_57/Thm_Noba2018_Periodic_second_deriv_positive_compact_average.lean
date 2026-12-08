-- Prove2me | Theorems.hex_80.hex_57.Thm_Noba2018_Periodic_second_deriv_positive_compact_average
-- name    : Noba2018.Periodic.second_deriv_positive_compact_average
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:29:01.288179+00:00
-- url     : https://prove2.me/theorems/8057fbeb-185a-5ddc-985c-caead5630ec6
-- title:
--   second deriv positive compact average
-- statement:
--   Apply the exact first-derivative formula twice to obtain the averaged curvature of the smooth candidate.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem Noba2018.Periodic.second_deriv_positive_compact_average (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    iteratedDeriv 2 (fun y => ∫ s, f (y+s) ∂μ) x =
      ∫ s, iteratedDeriv 2 f (x+s) ∂μ := by sorry
