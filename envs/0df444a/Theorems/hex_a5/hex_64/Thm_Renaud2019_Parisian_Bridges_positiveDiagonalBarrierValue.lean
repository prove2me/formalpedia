-- Prove2me | Theorems.hex_a5.hex_64.Thm_Renaud2019_Parisian_Bridges_positiveDiagonalBarrierValue
-- name    : Renaud2019.Parisian.Bridges.positiveDiagonalBarrierValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:49:13.992498+00:00
-- url     : https://prove2.me/theorems/a56458a7-f874-540b-b5a3-e53bf337995b
-- title:
--   The reflected diagonal cash at positive barrier equals the scale ratio
-- statement:
--   The successive record weights are powers of the one-step weight. Bound the latter by two uncontrolled exits and squeeze their integrated geometric bounds to the derivative ratio.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_03.hex_d9.Thm_Renaud2019_Parisian_Bridges_expectedReflectedRecordWeight
import Theorems.hex_86.hex_74.Thm_Renaud2019_Parisian_Bridges_reflectedPrefixExitWeights
import Theorems.hex_63.hex_af.Thm_Renaud2019_Parisian_Bridges_barrierCashInLevels
import Theorems.hex_51.hex_e6.Thm_Renaud2019_Parisian_Bridges_geometricRecordIntegralSandwich
import Theorems.hex_a4.hex_56.Thm_Renaud2019_Parisian_Bridges_barrierRatioDerivativeSqueeze
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveDiagonalBarrierValue {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 < b)
    (hP : IsParisianPolicy L b (barrierStrategy L b b))
    (Z : ℝ → ℝ) (hZ : ∀ x, 0 < Z x) (g : ℝ) (hg : 0 < g) (hD : HasDerivAt Z g b)
    (hE : ∀ x a : ℝ, x ≤ a → 0 ≤ a →
      killedUpValue L p q x a = ENNReal.ofReal (Z x/Z a)) :
    occupationPolicyValue L p q b (barrierStrategy L b b) = ENNReal.ofReal (Z b/g) := by sorry
