-- Prove2me | Theorems.hex_ce.hex_4a.Thm_DynPrincipalAgent_HJB_eq_2_20_a_priori_from
-- name    : DynPrincipalAgent.HJB.eq_2_20_a_priori_from
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:23:51.050626+00:00
-- url     : https://prove2.me/theorems/ce4a8d63-242a-51f6-87a1-d84a5e333099
-- title:
--   (2.20) from a random time: $\mathbb E^{\theta,Z}[\mathbf 1_A\int_\sigma^T(|Z|^2+C_0-\eta)]\le C\delta\,\mathbb P^{\theta,Z}(A)$
-- statement:
--   Let Assumption 2.2 hold, $t<T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$ with state process $X=\mathcal X^{\theta;t,x,\eta,Z}$. Let $\mathbb P^{\theta,Z}$ be computed from an almost surely continuous version $I$ of $\int I^h(\theta;s,Z_s)\mathbf 1_{[t,T]}(s)\,dB_s$. Let $\sigma\in[t,T]$ be an optional time and $A\in\mathcal F_{\sigma+}$, i.e. $A\cap\{\sigma<s\}\in\mathcal F^t_s$ for all $s$. Suppose that, almost surely on $A$, $\overline L^\theta_\sigma-X_\sigma\le\delta$ for some $\delta\ge0$. Then
--
--   $$
--   \mathbb E^{\theta,Z}\Big[\mathbf 1_A\int_\sigma^T\big(|Z_r|^2+C_0-\eta_r\big)\,dr\Big]\le(2\Lambda_0^3+\Lambda_0)\,\delta\;\mathbb P^{\theta,Z}(A).
--   $$
--
--   This is the first estimate of Lemma 2.5, (2.20), started from a random time. In integrated form over events of $\mathcal F_{\sigma+}$ it replaces the conditional statement $\mathbb E^{\theta,Z}_{\sigma}[\int_\sigma^T(|Z|^2+C_0-\eta)\,dr]\le C(\overline L^\theta_\sigma-X_\sigma)$. The paper uses it at $\sigma=\hat\tau$ to bound $I_1$ in the proof of Proposition 4.2 (i).
--
--   **Formalization Note.** The left-hand side is a lower Lebesgue integral of the nonnegative integrand. $X$ is the platform's `fwd`, and $\sigma$ is an optional time of the non-completed filtration $\mathbb F^t$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 2.5, (2.20), p. 9 (proof p. 38-39), applied at the random time τ̂ in the proof of Proposition 4.2 (i), estimate of I_1, p. 22.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_2_20_a_priori_from {Ω : Type} [mΩ : MeasurableSpace Ω] {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
    (hM : M.A22) (S : Setting Ω) (t : ℝ≥0) (htT : t < M.T) (x : ℝ)
    (η Z J I : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t x η Z J)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    {σ : Ω → ℝ≥0} (hσ : ∀ s, MeasurableSet[S.filt t s] {ω | σ ω < s})
    (hσb : ∀ ω, t ≤ σ ω ∧ σ ω ≤ M.T)
    {A : Set Ω} (hAσ : ∀ s, MeasurableSet[S.filt t s] (A ∩ {ω | σ ω < s}))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ᵐ ω ∂S.P, ω ∈ A → M.Lbar θ (σ ω) - M.fwd θ t x η Z J (σ ω) ω ≤ δ) :
    ∫⁻ ω in A, ∫⁻ r in Icc (σ ω : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ∂volume
        ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
      ≤ ENNReal.ofReal ((2 * M.Λ₀ ^ 3 + M.Λ₀) * δ) *
        M.girsanov S t (M.alpha (fun _ _ => θ) Z) I A := by sorry
end DynPrincipalAgent.HJB
