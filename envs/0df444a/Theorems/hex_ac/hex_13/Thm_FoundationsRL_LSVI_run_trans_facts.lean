-- Prove2me | Theorems.hex_ac.hex_13.Thm_FoundationsRL_LSVI_run_trans_facts
-- name    : FoundationsRL.LSVI.run_trans_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:31.750826+00:00
-- url     : https://prove2.me/theorems/ac1399d0-c988-535d-b0a2-b209fad47ee6
-- title:
--   Transitions along an LSVI-UCB run: conditional mean of value functions
-- statement:
--   Transition facts along a run of LSVI-UCB.
--
--   In the setting of an LSVI-UCB run on a low-rank MDP, fix an episode $t\in[T]$, a layer $1\le h<H$, and a random value function $V:\mathcal S\times\Omega\to[-1,1]$ such that each $V(x,\cdot)$ is $\mathcal F_{(t,h)}$-measurable. Then $\omega\mapsto\sum_yP^M_h(y\mid s^t_h,a^t_h)V(y)$ is $\mathcal F_{(t,h)}$-measurable, $\omega\mapsto V(s^t_{h+1})$ is $\mathcal F_{(t,h+1)}$-measurable, and for every bounded $\mathcal F_{(t,h)}$-measurable $Y$,
--   $$\mathbb E\Big[Y\Big(V(s^t_{h+1})-\sum_yP^M_h(y\mid s^t_h,a^t_h)V(y)\Big)\Big]=0.$$
--
--   This is identity (7.9) in integrated form, for value functions that may themselves depend on the past.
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

theorem run_trans_facts {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t h : ℕ) (ht : t ∈ Finset.Icc 1 T) (hh : h ∈ Finset.Ico 1 H) (V : S → Ω → ℝ)
    (hV : ∀ x, Measurable[𝓕 (timeIdx H t h)] (V x)) (hVb : ∀ x ω, |V x ω| ≤ 1) :
    Measurable[𝓕 (timeIdx H t h)]
      (fun ω => ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * V y ω) ∧
    Measurable[𝓕 (timeIdx H t (h + 1))] (fun ω => V (st t (h + 1) ω) ω) ∧
    (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t h)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * (V (st t (h + 1) ω) ω -
        ∑' y, (M.P h (st t h ω) (pol t h (st t h ω) ω) y).toReal * V y ω) ∂μ = 0) := by
  sorry

end FoundationsRL.LSVI
