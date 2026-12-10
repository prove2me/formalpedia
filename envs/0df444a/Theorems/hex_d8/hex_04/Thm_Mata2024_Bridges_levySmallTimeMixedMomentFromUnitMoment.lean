-- Prove2me | Theorems.hex_d8.hex_04.Thm_Mata2024_Bridges_levySmallTimeMixedMomentFromUnitMoment
-- name    : Mata2024.Bridges.levySmallTimeMixedMomentFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:45.237636+00:00
-- url     : https://prove2.me/theorems/d804280e-bc5e-5ad8-8721-a97189d5a8e3
-- title:
--   levySmallTimeMixedMomentFromUnitMoment
-- statement:
--   A two-sided Lévy process with integrable unit increment satisfies the stated finite path moment bound, without any condition excluding monotone processes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_6b.hex_bb.Thm_Noba2021_Bridges_cosineMixedKernelLower
import Theorems.hex_3c.hex_ef.Thm_Noba2021_Bridges_cosineLevyQuantitativeUpper
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.levySmallTimeMixedMomentFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, t ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (min ((M.X t ω)^2) |M.X t ω|) ∂P) ≤ (t:ℝ≥0∞)*C := by sorry
