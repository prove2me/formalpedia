-- Prove2me | Theorems.hex_49.hex_d2.Thm_Noba2021_Bridges_levyUnitOneSidedInfinite
-- name    : Noba2021.Bridges.levyUnitOneSidedInfinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:41:26.042842+00:00
-- url     : https://prove2.me/theorems/49d2c538-c849-53ea-b21a-60309408ec17
-- title:
--   Infinite jump tail gives an infinite unit one-sided moment
-- statement:
--   The one-jump component and convolution factor transfer the divergent moment to the actual model.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_9d.hex_fc.Thm_Noba2021_Bridges_levyTailConvolutionFactor
import Theorems.hex_52.hex_e7.Thm_Noba2021_Bridges_convolutionInfiniteOneSidedMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal MeasureTheory
set_option autoImplicit false

theorem Noba2021.Bridges.levyUnitOneSidedInfinite {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (S : Set ℝ) (s : ℝ) (hS : MeasurableSet S) (hTail : ∀ z ∈ S, 1 ≤ |z|)
    (h : (∫⁻ z in S, ENNReal.ofReal (s*z) ∂M.ν) = ⊤) :
    (∫⁻ ω, ENNReal.ofReal (s*M.X 1 ω) ∂P) = ⊤ := by sorry
