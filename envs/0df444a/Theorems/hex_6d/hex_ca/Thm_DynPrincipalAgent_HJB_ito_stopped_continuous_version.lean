-- Prove2me | Theorems.hex_6d.hex_ca.Thm_DynPrincipalAgent_HJB_ito_stopped_continuous_version
-- name    : DynPrincipalAgent.HJB.ito_stopped_continuous_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:32:49.868071+00:00
-- url     : https://prove2.me/theorems/6dca0e69-72c5-5d7c-81cf-ba04d8062686
-- title:
--   Continuous version of the stopped Itô integral $\int_t^{\tau\wedge s}G\,dB$
-- statement:
--   Let $B$ be the Brownian motion of the setting, $\mathbb F^t$ the filtration of the shifted Brownian motion $B^t$, and $t<T$. Let $I=\int_0^\cdot G\,dB$ be the Itô integral of $G$ on $[0,T]$ for $\mathbb F^t$, with almost surely continuous paths on $[t,T]$, and let $\tau$ be an $\mathbb F^t$-stopping time with $t\le\tau\le T$. Then the stopped integrand $G\,\mathbf 1_{(t,\tau]}$ has an Itô integral $J$ (adapted to $\mathbb F^t$) such that, almost surely, simultaneously for all $s\ge0$,
--   $$
--   J_s=I_{\tau\wedge((s\vee t)\wedge T)}-I_t .
--   $$
--   In particular $J$ has almost surely continuous paths on $[t,T]$, so $\int G\mathbf 1_{(t,\tau]}\,dB$ is a stochastic integral in the sense required by the admissible set (2.15).
--
--   This is the existence of a continuous version of the stopped integral $\int_t^{\tau\wedge s}G\,dB$. It is what makes a contract whose sensitivity is switched off (or switched to another contract) at a quitting time admissible: for example the contract (4.13) in Lemma 4.7, which pays $(C_0,1)$ until $\tau^\delta$, and the contract (4.15) in the proof of Proposition 4.2 (i).
--
--   **Formalization Note.** The filtration is not completed, so the version is built explicitly: $J_s=\lim_n I_{\sigma_n}-I_t$ with dyadic stopping times $\sigma_n\downarrow\tau\wedge s$, which are $\mathcal F^t_s$-measurable. The Itô integral is `Peng1990.SMP.IsItoIntegral`, and the stopping-time property is measurability of $\{\tau\le s\}$.
-- source:
--   Standard (e.g. Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Proposition 3.2.10 / Problem 3.2.27); used for the stopped contracts in J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (4.13), proof of Proposition 4.2 (4.15).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_stopped_continuous_version {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J ∧
      ∀ᵐ ω ∂S.P, ∀ s, J s ω = I (min (τ ω) (min (max s t) T)) ω - I t ω := by sorry
end DynPrincipalAgent.HJB
