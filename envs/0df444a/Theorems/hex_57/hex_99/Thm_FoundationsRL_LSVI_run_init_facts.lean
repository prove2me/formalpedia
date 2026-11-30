-- Prove2me | Theorems.hex_57.hex_99.Thm_FoundationsRL_LSVI_run_init_facts
-- name    : FoundationsRL.LSVI.run_init_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:37.703565+00:00
-- url     : https://prove2.me/theorems/5799529b-cac7-5142-b16b-f1ae5a38f6e7
-- title:
--   Initial states along an LSVI-UCB run: conditional mean
-- statement:
--   Initial-state facts along a run of LSVI-UCB.
--
--   In the setting of an LSVI-UCB run with $H\ge1$, fix $t\in[T]$ and a random function $V:\mathcal S\times\Omega\to[-1,1]$ with each $V(x,\cdot)$ measurable with respect to $\mathcal F_{(t,0)}$ (the information before episode $t$). Then $\sum_yd_1(y)V(y)$ is $\mathcal F_{(t,0)}$-measurable, $V(s^t_1)$ is $\mathcal F_{(t,1)}$-measurable, and for every bounded $\mathcal F_{(t,0)}$-measurable $Y$,
--   $$\mathbb E\Big[Y\Big(V(s^t_1)-\sum_yd_1(y)V(y)\Big)\Big]=0.$$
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

theorem run_init_facts {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol) (hH : 1 ≤ H)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (V : S → Ω → ℝ)
    (hV : ∀ x, Measurable[𝓕 (timeIdx H t 0)] (V x)) (hVb : ∀ x ω, |V x ω| ≤ 1) :
    Measurable[𝓕 (timeIdx H t 0)] (fun ω => ∑' y, (M.d1 y).toReal * V y ω) ∧
    Measurable[𝓕 (timeIdx H t 1)] (fun ω => V (st t 1 ω) ω) ∧
    (∀ Y : Ω → ℝ, Measurable[𝓕 (timeIdx H t 0)] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * (V (st t 1 ω) ω - ∑' y, (M.d1 y).toReal * V y ω) ∂μ = 0) := by
  sorry

end FoundationsRL.LSVI
