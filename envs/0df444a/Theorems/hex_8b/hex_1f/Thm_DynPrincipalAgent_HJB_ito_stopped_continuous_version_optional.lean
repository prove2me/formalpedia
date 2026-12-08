-- Prove2me | Theorems.hex_8b.hex_1f.Thm_DynPrincipalAgent_HJB_ito_stopped_continuous_version_optional
-- name    : DynPrincipalAgent.HJB.ito_stopped_continuous_version_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:02:48.478295+00:00
-- url     : https://prove2.me/theorems/8b1f3b53-4b95-5ffd-b5c9-52ddcd24242b
-- title:
--   Continuous version of the stopped Itô integral at an optional time
-- statement:
--   Let $B$ be the Brownian motion of the setting, $\mathbb F^t$ the filtration of $B^t$, and $t<T$. Let $I=\int_0^\cdot G\,dB$ be the Itô integral of $G$ on $[0,T]$ for $\mathbb F^t$, with almost surely continuous paths on $[t,T]$, and let $\tau$ be an $\mathbb F^t$-optional time ($\{\tau<s\}\in\mathcal F^t_s$ for all $s$) with $t\le\tau\le T$. Then the integrand $G\,\mathbf 1_{(t,\tau]}$ has an ($\mathbb F^t$-adapted) Itô integral $J$ such that, almost surely, simultaneously for all $s\ge0$,
--   $$
--   J_s=I_{\tau\wedge((s\vee t)\wedge T)}-I_t .
--   $$
--   In particular $J$ is almost surely continuous on $[t,T]$.
--
--   This is the version of the stopped integral $\int_t^{\tau\wedge s}G\,dB$ used for contracts that change at a quitting time, such as (4.13) and (4.15) in Section 4. It is stated for optional times, which is the measurability that quitting times provably have.
--
--   **Formalization Note.** Optionality is stated as measurability of $\{\tau<s\}$. For such $\tau$ and every $u$, the time $\tau\wedge u$ is $\mathcal F^t_u$-measurable; this is all the construction of the version needs.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 (p. 14), Lemma 4.7 (4.13) and proof of Proposition 4.2 (i) (4.15), pp. 21; quitting times (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_stopped_continuous_version_optional {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    ∃ J, IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J ∧
      ∀ᵐ ω ∂S.P, ∀ s, J s ω = I (min (τ ω) (min (max s t) T)) ω - I t ω := by sorry
end DynPrincipalAgent.HJB
