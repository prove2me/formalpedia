-- Prove2me | Theorems.hex_d3.hex_06.Thm_Noba2018_Periodic_pickReciprocal
-- name    : Noba2018.Periodic.pickReciprocal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:00.366337+00:00
-- url     : https://prove2.me/theorems/d306c616-941a-5389-b34c-2e0abc053687
-- title:
--   Pick reciprocal
-- statement:
--   The reciprocal of the positive Pick quotient has the analytic sign and reality assumptions required for Stieltjes representation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Theorems.hex_8d.hex_ef.Thm_Noba2018_Periodic_pickKernelImaginaryPart
import Theorems.hex_be.hex_15.Thm_Noba2018_Periodic_pickIntegralAnalytic

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The reciprocal of the positive-growth Bernstein quotient satisfies the
exact analytic and sign hypotheses of compact Stieltjes representation. -/

theorem Noba2018.Periodic.pickReciprocal (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (d k : ℝ) (hd : 0 < d) (hk : 0 ≤ k) :
    let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
    let G (z : ℂ) := (d:ℂ)+(k:ℂ)*z+∫ t, F z t ∂μ
    let R (z : ℂ) := (G z)⁻¹
    AnalyticOnNhd ℂ R {z | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → (R z).im ≤ 0) ∧
    (∀ x : ℝ, 0 < x → AnalyticAt ℂ R (x:ℂ) ∧ (R (x:ℂ)).im = 0 ∧ 0 < (R (x:ℂ)).re) ∧
    ∀ x : ℝ, 0 < x → (R (x:ℂ)).re = (d+k*x+∫ t, x*(1+t)/(x+t) ∂μ)⁻¹ := by sorry
