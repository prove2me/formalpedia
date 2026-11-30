-- Prove2me | Theorems.hex_b9.hex_e1.Thm_FoundationsRL_LSVI_regret_martingale
-- name    : FoundationsRL.LSVI.regret_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:30.694749+00:00
-- url     : https://prove2.me/theorems/b9e1b02e-5ed1-58d7-880a-4dbbcd2d60b6
-- title:
--   Azuma–Hoeffding bound for the regret martingale
-- statement:
--   Azuma–Hoeffding step of Proposition 46.
--
--   For a run of LSVI-UCB on a low-rank MDP and $\delta\in(0,1)$, with the martingale differences $\xi^t_h$ of the clipped value gaps (definition `FoundationsRL_LSVI_Aux`),
--   $$\mu\Big(\sum_{t=1}^T\sum_{h=0}^{H-1}\xi^t_h>\sqrt{2TH\log(2/\delta)}\Big)\le\delta/2.$$
--
--   This is the Hoeffding step on p. 137, applied to residuals clipped at $1$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem regret_martingale {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ δ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol) :
    μ {ω | Real.sqrt (2 * T * H * Real.log (2 / δ)) <
        ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H,
          regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
            (fun j k => θhat j k ω) t h} ≤ ENNReal.ofReal (δ / 2) := by
  sorry

end FoundationsRL.LSVI
