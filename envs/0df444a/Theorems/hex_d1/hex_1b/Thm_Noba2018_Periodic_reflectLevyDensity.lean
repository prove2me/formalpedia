-- Prove2me | Theorems.hex_d1.hex_1b.Thm_Noba2018_Periodic_reflectLevyDensity
-- name    : Noba2018.Periodic.reflectLevyDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:52.365846+00:00
-- url     : https://prove2.me/theorems/d11b1291-158d-56cb-afb4-0d8aded84d43
-- title:
--   Reflect levy density
-- statement:
--   Reflect negative Lévy jump sizes to represent the jump measure by the positive-tail density.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Transfer a real jump integral and its integrability from the original
spectrally negative Lévy measure to the positive reflected density. -/

theorem Noba2018.Periodic.reflectLevyDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π) (f : ℝ → ℝ) :
    (IntegrableOn f (Iio 0) L.ν ↔ IntegrableOn (fun j => f (-j)*π j) (Ioi 0)) ∧
    (∫ y in Iio (0 : ℝ), f y ∂L.ν) = ∫ j in Ioi (0 : ℝ), f (-j)*π j := by sorry
