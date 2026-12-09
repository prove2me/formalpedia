-- Prove2me | Theorems.hex_9d.hex_fc.Thm_Noba2021_Bridges_levyTailConvolutionFactor
-- name    : Noba2021.Bridges.levyTailConvolutionFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:37:42.513952+00:00
-- url     : https://prove2.me/theorems/9dfc0e36-f469-5700-9c6e-623a034d92ca
-- title:
--   Large-jump tail factor of the unit Lévy law
-- statement:
--   Split the triplet into the selected finite tail and a remaining Lévy law, then identify the convolution by characteristic functions.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_a9.hex_86.Thm_Noba2021_Bridges_compoundPoissonLawDominates
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal MeasureTheory
set_option autoImplicit false

theorem Noba2021.Bridges.levyTailConvolutionFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (S : Set ℝ) (hS : MeasurableSet S) (hTail : ∀ z ∈ S, 1 ≤ |z|) :
    ∃ C D : Measure ℝ, IsProbabilityMeasure C ∧ IsProbabilityMeasure D ∧
      ENNReal.ofReal (Real.exp (-(M.ν S).toReal)) • M.ν.restrict S ≤ C ∧
      P.map (M.X 1) = C ∗ D := by sorry
