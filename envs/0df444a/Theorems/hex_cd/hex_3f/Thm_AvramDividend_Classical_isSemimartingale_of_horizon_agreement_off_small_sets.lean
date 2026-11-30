-- Prove2me | Theorems.hex_cd.hex_3f.Thm_AvramDividend_Classical_isSemimartingale_of_horizon_agreement_off_small_sets
-- name    : AvramDividend.Classical.isSemimartingale_of_horizon_agreement_off_small_sets
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:14:02.608471+00:00
-- url     : https://prove2.me/theorems/cd3f36e4-3a87-59cf-8247-e556f5391b0f
-- title:
--   Semimartingale from compact-horizon agreement outside vanishing-probability sets
-- statement:
--   At a fixed deterministic horizon, stop each approximating semimartingale and the target process. The target stopped process is adapted and càdlàg. The stopped approximants are good integrators, and agree with the entire stopped target path off the corresponding exceptional set. The imported StochLean good-integrator closure theorem yields the good-integrator property since the exceptional probabilities tend to zero. This holds at every deterministic horizon, proving the original semimartingale predicate. This bridge is designed for globally smooth logarithmic approximations to positive exponential martingales.
-- source:
--   StochLean, source proof isGoodIntegrator_of_eq_off_small_sets (06c43ba8-46b5-4a03-a366-285344c785c1); Avram, Palmowski and Pistorius (2007), Proposition 4(i).

import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem AvramDividend.Classical.isSemimartingale_of_horizon_agreement_off_small_sets
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → ℝ)
    (ha : Adapted F X) (hc : HasCadlagPaths X P)
    (happrox : ∀ T : ℝ≥0, ∃ (Y : ℕ → ℝ≥0 → Ω → ℝ) (E : ℕ → Set Ω),
      (∀ n, IsSemimartingale (Y n) F P) ∧
      (∀ n ω, ω ∉ E n → ∀ t : ℝ≥0, t ≤ T → X t ω = Y n t ω) ∧
      Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    IsSemimartingale X F P := by sorry
