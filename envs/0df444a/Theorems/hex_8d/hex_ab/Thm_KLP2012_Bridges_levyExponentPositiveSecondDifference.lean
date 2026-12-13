-- Prove2me | Theorems.hex_8d.hex_ab.Thm_KLP2012_Bridges_levyExponentPositiveSecondDifference
-- name    : KLP2012.Bridges.levyExponentPositiveSecondDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:42.644697+00:00
-- url     : https://prove2.me/theorems/8dab2cb8-0e64-5b1f-ac74-0330875ff0a2
-- title:
--   A nonmonotone Lévy driver has strictly positive unit-step second difference of the Laplace exponent
-- statement:
--   A nonmonotone Lévy driver has strictly positive unit-step second difference of the Laplace exponent.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
noncomputable section

theorem KLP2012.Bridges.levyExponentPositiveSecondDifference {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬X.HasMonotonePaths) (θ : ℝ) (hθ : 0≤θ) :
    0<X.ψ (θ+2)+X.ψ θ-2*X.ψ (θ+1)  := by sorry
