-- Prove2me | Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
-- name    : Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:37.82818+00:00
-- url     : https://prove2.me/theorems/ac691aaa-b55a-5d26-9860-cfa1800e71d1
-- title:
--   Generator integrability for a sufficiently smooth zero-extended value
-- statement:
--   Take a Dirac shift in the proved product jump-integrability result and use no negative-mean assumption.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f6.hex_36.Thm_Noba2018_Periodic_averaged_generator_jump_integrable_on_product
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (hZero : ∀ t < 0, f t = 0) (hCont : ContinuousOn f (Ici 0))
    (hSmooth : KLP2012.SufficientlySmooth L f) :
    ∀ x > 0, L.GeneratorIntegrable f x := by sorry
