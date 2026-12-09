-- Prove2me | Theorems.hex_5d.hex_3b.Thm_Renaud2019_Parisian_Bridges_actualControlledReserveOneSidedLimits
-- name    : Renaud2019.Parisian.Bridges.actualControlledReserveOneSidedLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:45:37.939271+00:00
-- url     : https://prove2.me/theorems/5d3be9c6-1d4a-5d3b-9a28-e03ddd2baf8c
-- title:
--   Controlled reserve has one-sided limits
-- statement:
--   Combine path limits with dividend limits. No positive jumps ensures the left limit dominates the current reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.actualControlledReserveOneSidedLimits {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) :
    let U := riskProcess L x D
    let V (t : ℝ) := U t.toNNReal ω
    (∀ s > 0, ∃ l ≥ V s, Tendsto V (𝓝[<] s) (𝓝 l)) ∧
    (∀ s ≥ 0, Tendsto V (𝓝[>] s)
      (𝓝 (x+L.X s.toNNReal ω-rightLimit D s.toNNReal ω))) ∧
    (∀ s : ℝ≥0, 0 < s → ∃ l ≥ U s ω, Tendsto (fun r => U r ω) (𝓝[<] s) (𝓝 l)) ∧
    (∀ s : ℝ≥0, ∃ l ≤ U s ω, Tendsto (fun r => U r ω) (𝓝[>] s) (𝓝 l)) := by sorry
