-- Prove2me | Theorems.hex_b2.hex_8e.Thm_FoundationsRL_LSVI_gapClip_measurable
-- name    : FoundationsRL.LSVI.gapClip_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:40.677659+00:00
-- url     : https://prove2.me/theorems/b28ec959-63e1-4b70-8db1-ec036018e9dc
-- title:
--   The clipped value gap of LSVI-UCB is predictable
-- statement:
--   Measurability of the clipped value gap.
--
--   In the setting of an LSVI-UCB run on a low-rank MDP, for every episode $t\in[T]$, layer $h\in[H]$ and state $x$, the clipped gap
--   $$g^t_h(x)=\mathrm{clip}\big(\bar Q^t_h(x,\hat\pi^t_h(x))-Q^{M,\hat\pi^t}_h(x,\hat\pi^t_h(x))\big)$$
--   is measurable with respect to $\mathcal F_{(t,0)}$, the information available before episode $t$.
--
--   This makes the regret decomposition of Proposition 46 a martingale with respect to the interaction filtration.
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

theorem gapClip_measurable {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (h : ℕ) (hh : h ∈ Finset.Icc 1 H) (x : S) :
    Measurable[𝓕 (timeIdx H t 0)] (fun ω => gapClip M ϕ R H (fun j k => st j k ω)
      (fun j k y => pol j k y ω) (fun j k => θhat j k ω) t h x) := by
  sorry

end FoundationsRL.LSVI
