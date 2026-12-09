-- Prove2me | Theorems.hex_50.hex_9a.Thm_Renaud2019_Parisian_Bridges_m4DeterministicDyadicPolicyDensity
-- name    : Renaud2019.Parisian.Bridges.m4DeterministicDyadicPolicyDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:00:16.963648+00:00
-- url     : https://prove2.me/theorems/509a71a9-a80e-58b7-9478-9c75f1e52f55
-- title:
--   Deterministic dyadic policies approximate admissible cash
-- statement:
--   Build funded delayed payments with convergent inverse level clocks and apply Fatou to occupation-discounted cash.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_ff.hex_87.Thm_Renaud2019_Parisian_Bridges_m4GreedySampledGridPolicy
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_37.hex_1c.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridClockLimit
import Theorems.hex_80.hex_09.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridPaidLevelClock
import Theorems.hex_91.hex_c6.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridClockTruncationLimit
import Theorems.hex_1c.hex_b8.Thm_Renaud2019_Parisian_Bridges_m4OrderedGridRunningCashBound
import Theorems.hex_d4.hex_7f.Thm_Renaud2019_Parisian_Bridges_m4DyadicPhysicalGridHorizon
import Theorems.hex_fd.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4DelayedPolicyValueFatou
import Theorems.hex_9a.hex_73.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentRightLimit
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Finite deterministic dyadic grids approximate the actual objective of
every admissible history-dependent policy in the original filtration.
This is the zero-start density needed in the recovery-value lower bound. -/

theorem Renaud2019.Parisian.Bridges.m4DeterministicDyadicPolicyDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (hp : 0 ≤ p)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    ∃ Dg : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, IsParisianPolicy L x (Dg n) ∧
        ∃ d : Fin (N n) → Ω → ℝ,
          (∀ i : Fin (N n), Measurable[(isStoppingTime_const 𝓕 (g n i)).measurableSpace] (d i)) ∧
          (∀ (i : Fin (N n)) ω, 0 ≤ d i ω) ∧
          ∀ t ω, Dg n t ω = ∑ i : Fin (N n), if g n i < t then d i ω else 0) ∧
      occupationPolicyValue L p q x D ≤ liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by sorry
