-- Prove2me | Theorems.hex_ab.hex_82.Thm_Noba2021_Bridges_largeJumpMomentImpliesUnitMoment
-- name    : Noba2021.Bridges.largeJumpMomentImpliesUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:01:02.691611+00:00
-- url     : https://prove2.me/theorems/ab82e661-32d5-5719-a277-3eb898959e8a
-- title:
--   Large-jump first moment implies integrable unit increment
-- statement:
--   The cosine and compensated sine integrals control the real and imaginary exponent parts and imply the first absolute moment of the unit increment.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
import Theorems.hex_58.hex_af.Thm_Noba2021_Bridges_cosineTonelliLevyMomentSufficient
import Theorems.hex_7a.hex_0c.Thm_Noba2021_Bridges_cosineTonelliFiniteMeasureMoment
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_3c.hex_59.Thm_Noba2021_Bridges_realPartLevyExponent
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.largeJumpMomentImpliesUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hbig : (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) :
    Integrable (M.X 1) P := by sorry
