-- Prove2me | Theorems.hex_58.hex_af.Thm_Noba2021_Bridges_cosineTonelliLevyMomentSufficient
-- name    : Noba2021.Bridges.cosineTonelliLevyMomentSufficient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:53:15.587268+00:00
-- url     : https://prove2.me/theorems/58afb788-548f-5572-886f-fa00d816320f
-- title:
--   Tail moment suffices for finite Lévy cosine integral
-- statement:
--   The finite small-jump quadratic mass and finite large absolute moment imply integrability of the cosine transform in the frequency variable.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cosineTonelliLevyMomentSufficient (μ : Measure ℝ) (hν : IsLevyMeasure μ)
    (hbig : (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂μ) < ⊤) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤ := by sorry
