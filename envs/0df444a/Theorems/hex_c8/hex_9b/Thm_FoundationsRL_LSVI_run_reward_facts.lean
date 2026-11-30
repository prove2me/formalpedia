-- Prove2me | Theorems.hex_c8.hex_9b.Thm_FoundationsRL_LSVI_run_reward_facts
-- name    : FoundationsRL.LSVI.run_reward_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:12.145079+00:00
-- url     : https://prove2.me/theorems/c89b4c18-74de-449d-bd31-b3332c9d9d0b
-- title:
--   Rewards along an LSVI-UCB run: range, measurability, conditional mean
-- statement:
--   Reward facts along a run of LSVI-UCB.
--
--   Let $M$ be a low-rank MDP with features $\phi$ and let $(s^t_h,r^t_h,\hat\theta^t_h,\hat\pi^t)$ be a run of LSVI-UCB on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_n),\mu)$, with actions $a^t_h=\hat\pi^t_h(s^t_h)$. For every episode $t\in[T]$ and layer $h\in[H]$, writing $\mathcal G=\mathcal F_{(t,h)}$:
--
--   1. $r^t_h\in[0,1]$ almost surely, and $\mathbb E[r_h\mid s,a]\in[0,1]$ for all $(s,a)$;
--   2. $\phi(s^t_h,a^t_h)$ and $\mathbb E[r_h\mid s^t_h,a^t_h]$ are $\mathcal G$-measurable;
--   3. for every bounded $\mathcal G$-measurable $Y$, $$\mathbb E\big[Y\,(r^t_h-\mathbb E[r_h\mid s^t_h,a^t_h])\big]=0.$$
--
--   These are the conditional-mean properties of the rewards used in the analysis of the regression step (Lemma 27).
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

theorem run_reward_facts {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t h : ℕ) (ht : t ∈ Finset.Icc 1 T) (hh : h ∈ Finset.Icc 1 H) :
    (∀ᵐ ω ∂μ, rw t h ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x b, M.meanReward h x b ∈ Set.Icc (0 : ℝ) 1) ∧
    Measurable[𝓕 (timeIdx H t h)] (fun ω => ϕ (st t h ω) (pol t h (st t h ω) ω)) ∧
    Measurable[𝓕 (timeIdx H t h)]
      (fun ω => M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) ∧
    (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * (rw t h ω - M.meanReward h (st t h ω) (pol t h (st t h ω) ω)) ∂μ = 0) := by
  sorry

end FoundationsRL.LSVI
