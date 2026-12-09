-- Prove2me | Theorems.hex_db.hex_34.Thm_Renaud2019_Parisian_Bridges_upperKernelMassBound
-- name    : Renaud2019.Parisian.Bridges.upperKernelMassBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:17:48.924026+00:00
-- url     : https://prove2.me/theorems/db3407af-e3ac-55a9-9575-61b143091a7b
-- title:
--   Upper-potential kernel is uniformly contractive
-- statement:
--   Discard the nonnegative-reserve mask to bound mass by discounted time until passage, and use the exact upper-passage transform.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_71.hex_e4.Thm_Renaud2019_Parisian_Bridges_upperKilledPotentialTest
import Theorems.hex_34.hex_e6.Thm_Renaud2019_Parisian_Bridges_discountedTimeMass
import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.upperKernelMassBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r p : ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hpr : p ≤ r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L r W) (hV : IsScaleFunction L (r+1) V)
    (hmW : Measurable W) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    ENNReal.ofReal p * (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal
      (Real.exp (-phi L r*(a-x))*W (a-y)-W (x-y))) ≤
        ENNReal.ofReal (1-Real.exp (-phi L r*a)) := by sorry
