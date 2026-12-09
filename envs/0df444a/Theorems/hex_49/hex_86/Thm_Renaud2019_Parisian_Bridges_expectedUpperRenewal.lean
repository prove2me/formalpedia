-- Prove2me | Theorems.hex_49.hex_86.Thm_Renaud2019_Parisian_Bridges_expectedUpperRenewal
-- name    : Renaud2019.Parisian.Bridges.expectedUpperRenewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:23:31.636455+00:00
-- url     : https://prove2.me/theorems/49864743-a869-5ffb-9c3e-cb969864bc1d
-- title:
--   Actual Parisian exit satisfies the upper potential equation
-- statement:
--   Take expectations of the pathwise decomposition, interchange time and paths, use independent continuation, and identify the remaining potential by its density.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_fc.hex_12.Thm_Renaud2019_Parisian_Bridges_actualPathDuhamel
import Theorems.hex_73.hex_65.Thm_Renaud2019_Parisian_Bridges_expectedParisianContinuation
import Theorems.hex_71.hex_e4.Thm_Renaud2019_Parisian_Bridges_upperKilledPotentialTest
import Theorems.hex_d9.hex_6c.Thm_Renaud2019_Parisian_first_passage
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.expectedUpperRenewal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q a : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L (p+q) W) (hV : IsScaleFunction L (p+q+1) V)
    (hmW : Measurable W) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ (∀ y, F y ≤ 1) ∧ (∀ x ≤ a, F x = killedUpValue L p q x a) ∧
      ∀ x ≤ a,
        let e := Real.exp (-phi L (p+q)*(a-x))
        F x = ENNReal.ofReal e + ENNReal.ofReal p *
          (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (e*W (a-y)-W (x-y))*F y) := by sorry
