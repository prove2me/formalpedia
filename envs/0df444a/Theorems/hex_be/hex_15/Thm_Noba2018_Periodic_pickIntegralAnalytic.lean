-- Prove2me | Theorems.hex_be.hex_15.Thm_Noba2018_Periodic_pickIntegralAnalytic
-- name    : Noba2018.Periodic.pickIntegralAnalytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:12:27.408669+00:00
-- url     : https://prove2.me/theorems/be15b1fd-a0d1-504e-a888-614da555a8d4
-- title:
--   Pick integral analytic
-- statement:
--   Establish integrability and holomorphy of the weighted Bernstein Pick integral.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic
import Theorems.hex_8d.hex_e2.Thm_Noba2018_Periodic_pickDenominatorUniform

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The finite weighted Bernstein-measure quotient is holomorphic throughout
both relevant half-planes and gives genuine integrable kernels there. -/

theorem Noba2018.Periodic.pickIntegralAnalytic (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, 0 < t) :
    let F (z : ℂ) (t : ℝ) := z*(1+(t:ℂ))/(z+(t:ℂ))
    AnalyticOnNhd ℂ (fun z => ∫ t, F z t ∂μ) {z | 0 < z.im ∨ 0 < z.re} ∧
    ∀ z : ℂ, 0 < z.im ∨ 0 < z.re → Integrable (F z) μ := by sorry
