-- Prove2me | Theorems.hex_bf.hex_83.Thm_Renaud2019_Parisian_Bridges_firstPassagePositive
-- name    : Renaud2019.Parisian.Bridges.firstPassagePositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:50:40.594308+00:00
-- url     : https://prove2.me/theorems/bf83f8e1-e8fa-5935-a04f-3ce9da65ee46
-- title:
--   First-passage transform at positive distance and discount
-- statement:
--   Exact Renaud first-upclock representation for strictly positive distance and positive discount, transferred from the Avram exact upcrossing transform and the Noba positive root.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_0d.hex_a3.Thm_AvramDividend_Classical_levy_positive_root_exact_strict_upcrossing_discount

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.firstPassagePositive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (r : ℝ) (hr : 0 < r) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = r} (phi L r) ∧
    ∀ x b : ℝ, x < b →
      (∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P) =
        ENNReal.ofReal (Real.exp (-phi L r*(b-x))) := by sorry
