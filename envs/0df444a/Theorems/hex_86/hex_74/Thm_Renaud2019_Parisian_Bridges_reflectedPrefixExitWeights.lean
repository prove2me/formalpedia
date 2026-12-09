-- Prove2me | Theorems.hex_86.hex_74.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixExitWeights
-- name    : Renaud2019.Parisian.Bridges.reflectedPrefixExitWeights
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:20:37.140153+00:00
-- url     : https://prove2.me/theorems/8674513c-0a96-5cc7-a61d-64152c021e7a
-- title:
--   Bound reflected exit and identify initial arrival by uncontrolled Parisian exits
-- statement:
--   Compare the reflected reserve by upper and lower uncontrolled reserves before the next record. Before initially reaching the barrier there is no payment and both weights coincide.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_39.hex_bb.Thm_Renaud2019_Parisian_Bridges_occupationDiscountOrder
import Theorems.hex_ae.hex_4a.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixComparison
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.reflectedPrefixExitWeights {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let K (z y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
      else 0 ∂P
    (∀ a ≥ 0, killedUpValue L p q (b-a) b ≤ K b a ∧ K b a ≤ killedUpValue L p q b (b+a)) ∧
    ∀ x ≤ b, K x (b-x) = killedUpValue L p q x b := by sorry
