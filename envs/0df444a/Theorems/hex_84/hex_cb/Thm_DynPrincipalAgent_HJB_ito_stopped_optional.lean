-- Prove2me | Theorems.hex_84.hex_cb.Thm_DynPrincipalAgent_HJB_ito_stopped_optional
-- name    : DynPrincipalAgent.HJB.ito_stopped_optional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:02:47.689324+00:00
-- url     : https://prove2.me/theorems/84cb2e99-8fc3-5204-823b-db68a3cdd815
-- title:
--   Stopped Itô integrals at optional times: $\int_t^T G\mathbf 1_{(t,\tau]}dB=I_\tau-I_t$
-- statement:
--   Let $B$ be the Brownian motion of the setting, $\mathbb F^t$ the filtration of the shifted Brownian motion $B^t$, and $t<T$. Let $I=\int_0^\cdot G\,dB$ be the Itô integral of $G$ on $[0,T]$ for $\mathbb F^t$, with almost surely continuous paths on $[t,T]$. Let $\tau$ be an $\mathbb F^t$-optional time, i.e. $\{\tau<s\}\in\mathcal F^t_s$ for all $s$, with $t\le\tau\le T$. If $J$ is the Itô integral of the stopped integrand $G\,\mathbf 1_{(t,\tau]}$, then
--   $$
--   J_T=I_\tau-I_t\qquad\text{almost surely.}
--   $$
--
--   This extends the stopped-integral identity from stopping times to optional times. The extension matters because quitting times, which are first entrance times of almost surely continuous processes, are only guaranteed to have optional-time versions in the non-completed filtration $\mathbb F^t$. Examples are (3.9), $\tau^\delta$ in (4.13), and $\overline\tau,\underline\tau$ in (4.15).
--
--   **Formalization Note.** The Itô integral is `Peng1990.SMP.IsItoIntegral`. Optionality is stated as measurability of $\{\tau<s\}$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 3.5 (p. 14), Lemma 4.7 (4.13) and proof of Proposition 4.2 (i) (4.15), pp. 21; quitting times (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem ito_stopped_optional {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω) {t T : ℝ≥0} (htT : t < T) {G I J : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral (S.filt t) S.P T S.B G I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t T))
    {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτt : ∀ ω, t ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun s ω => if t < s ∧ s ≤ τ ω then G s ω else 0) J) :
    J T =ᵐ[S.P] fun ω => I (τ ω) ω - I t ω := by sorry
end DynPrincipalAgent.HJB
