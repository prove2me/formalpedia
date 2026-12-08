-- Prove2me | Theorems.hex_8a.hex_35.Thm_Noba2018_Periodic_laplaceMixtureWeightedDecay
-- name    : Noba2018.Periodic.laplaceMixtureWeightedDecay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:43.212544+00:00
-- url     : https://prove2.me/theorems/8a35d540-354a-5cdc-8cfb-383f1aafc64c
-- title:
--   Decay of the discounted scale derivatives
-- statement:
--   Decay of the discounted scale derivatives.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.laplaceMixtureWeightedDecay (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ) (W : ℝ → ℝ)
    (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, Tendsto (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) atTop (𝓝 0) := by sorry
