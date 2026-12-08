-- Prove2me | Theorems.hex_ce.hex_b9.Thm_Noba2018_Periodic_Bridges_subprobability_approximate_estimate
-- name    : Noba2018.Periodic.Bridges.subprobability_approximate_estimate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:54:51.43238+00:00
-- url     : https://prove2.me/theorems/ceb98af3-a624-52d0-9d9f-cdbc77e16bca
-- title:
--   Subprobability approximate estimate
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.subprobability_approximate_estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hm : μ univ ≤ 1) (f H : Ω → ℝ) (f₀ ε C : ℝ)
    (hf : Measurable f) (hH : Integrable H μ) (hε : 0 ≤ ε)
    (hbound : ∀ᵐ w ∂μ, |f w-f₀| ≤ ε+C*H w) :
    Integrable f μ ∧
    |(∫ w, f w ∂μ)-f₀| ≤ ε+C*(∫ w, H w ∂μ)+|f₀| * |μ.real univ-1| := by sorry
