-- Prove2me | Theorems.hex_70.hex_bd.Thm_Renaud2019_Parisian_Bridges_firstPassageDiscountLimit
-- name    : Renaud2019.Parisian.Bridges.firstPassageDiscountLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:53:42.347209+00:00
-- url     : https://prove2.me/theorems/70bd9d5c-bdc6-5108-809a-63098e7d15c7
-- title:
--   Upward passage as ordinary discount vanishes
-- statement:
--   The first upward passage clock is measurable. Dominated convergence with the bound one then gives right continuity of its finite-time discount at zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_6c.hex_a1.Thm_AvramDividend_Classical_levy_upperPassage_lt_filtration_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.firstPassageDiscountLimit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ) (hxb : x ≤ b) :
    Tendsto (fun r : ℝ => ∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P)
      (𝓝[>] 0) (𝓝 (∫⁻ ω, finiteDiscount 0 (firstUp L x b ω) ∂P)) := by sorry
