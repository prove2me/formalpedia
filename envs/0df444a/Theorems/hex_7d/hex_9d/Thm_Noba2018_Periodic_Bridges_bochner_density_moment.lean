-- Prove2me | Theorems.hex_7d.hex_9d.Thm_Noba2018_Periodic_Bridges_bochner_density_moment
-- name    : Noba2018.Periodic.Bridges.bochner_density_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:11:24.508368+00:00
-- url     : https://prove2.me/theorems/7d9d0caf-8c1d-57b8-9206-5078a7b40fc9
-- title:
--   Bochner density moment
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bochner_density_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d f : Ω → ℝ) (hd : Measurable d) (hP : ∀ᵐ w ∂μ, 0 ≤ d w)
    (r : ℝ) (hr : 0 ≤ r) (hI : Integrable (fun w => d w*f w) μ) :
    let K := ENNReal.ofReal r • μ.withDensity (fun w => ENNReal.ofReal (d w))
    Integrable f K ∧ (∫ w, f w ∂K) = r*(∫ w, d w*f w ∂μ) := by sorry
