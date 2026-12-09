-- Prove2me | Theorems.hex_4e.hex_b6.Thm_Renaud2019_Parisian_Bridges_upperKernelNonnegative
-- name    : Renaud2019.Parisian.Bridges.upperKernelNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:36.640676+00:00
-- url     : https://prove2.me/theorems/4eb6e5fa-7176-54fb-b0cd-c4a56340c1fc
-- title:
--   Upper-killed potential kernel is nonnegative
-- statement:
--   The discounted probability of crossing the upper barrier before the lower barrier is bounded by the unrestricted upper-passage transform. If the scale denominator vanishes, both ordered scale values vanish.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.upperKernelNonnegative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (r : ℝ) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (a x y : ℝ) (hxa : x ≤ a) (hya : y ≤ a) :
    0 ≤ Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y) := by sorry
