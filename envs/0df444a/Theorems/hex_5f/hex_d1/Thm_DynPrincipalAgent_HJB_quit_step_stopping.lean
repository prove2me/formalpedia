-- Prove2me | Theorems.hex_5f.hex_d1.Thm_DynPrincipalAgent_HJB_quit_step_stopping
-- name    : DynPrincipalAgent.HJB.quit_step_stopping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:48:21.82093+00:00
-- url     : https://prove2.me/theorems/5fd17850-c48d-53b2-95fc-ce239e810a57
-- title:
--   Per-agent quitting estimate (quitting times are stopping times)
-- statement:
--   One-agent estimate behind Proposition 6.1 (i), for quitting times that are stopping times: each agent hired before $T$ quits with probability bounded away from one, up to the time he spends in office.
--
--   Let Assumptions 2.2 and 3.1 hold. Fix $\theta\in\Theta$, $(t,x)\in D_\theta$ and $(\eta,Z,\zeta)\in\mathcal A^{\infty,\theta}_{t,x}$ with associated quitting sequence $(\{\tau_i\}_{i\ge0},\mathcal X)$ as in (5.8). Assume that every $\tau_i$ is an $\mathbb F^t$-stopping time, as the source uses when it conditions on $\mathcal F_{\tau_i}$. Let $\mathbb P^{\zeta,Z}$ be the Girsanov measure of $\alpha_s=I^h(\zeta_s;s,Z_s)$ on $[t,T]$. Then there are constants $\gamma>0$ and $c\ge0$, depending only on $T$, $C_0$, $\Lambda_0$ and $\Lambda_1$, such that for every $i\ge1$
--   $$\gamma\,\mathbb P^{\zeta,Z}(\tau_i<T)\;\le\;\mathbb E^{\zeta,Z}\Big[\mathbf 1_{\{\tau_i<T,\ \tau_{i+1}=T\}}+c\,(\tau_{i+1}-\tau_i)\Big].$$
--   One can take $\gamma=1-e^{-1/(2\Lambda_0^4)}$ and $c=2\Lambda_0\Lambda_1$.
--
--   This is `quit_step` with the additional hypothesis that the quitting times are stopping times. As formalized, `quit_step` does not constrain $\theta\mapsto R^\theta,c^\theta$ to be measurable, so the later quitting times $\tau_2,\tau_3,\dots$ need not even be measurable. Summing over $i=1,\dots,n$ gives $\mathbb P^{\zeta,Z}(\tau_n<T)\le C/n$, which is Proposition 6.1 (i).
--
--   The proof replaces the source's use of the boundedness of $\mathcal X$ by an exponential supermartingale. Let $\lambda=\Lambda_0^{-3}$ and $W_s=\int_t^sZ\,dB-\int_t^s[f(\zeta_r;r,\eta_r)+H(\zeta_r;r,Z_r)]dr$. Then $e^{-\lambda W}$ is a $\mathbb P^{\zeta,Z}$-supermartingale. At each rehiring the forward utility starts $c^{\zeta_{\tau_i}}_{\tau_i}\ge1/\Lambda_0$ above the $\Lambda_1$-Lipschitz barrier, and quitting means hitting the barrier.
--
--   **Formalization Note** The stopping-time hypothesis reads $\{\tau_i\le s\}\in\mathcal F^t_s$ for all $i$ and $s$. The right-hand side is a lower Lebesgue integral in $[0,\infty]$, and $\tau_{i+1}-\tau_i$ is truncated subtraction in $[0,\infty]$.
-- source:
--   Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, Proof of Proposition 6.1 (i), p. 45 (the per-agent inequality before the summation over i, where the proof conditions on F_{τ_i}); uses Assumption 2.2 (p. 8), Assumption 3.1 (i),(iii) (p. 12), (2.12) (p. 9) and the quitting sequence (5.8) (p. 29).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem quit_step_stopping : ∀ (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ), ∃ γ c : ℝ, 0 < γ ∧ 0 ≤ c ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      ((t : ℝ), x) ∈ M.D θ →
      ∀ (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
        (X : ℝ≥0 → Ω → ℝ), M.InAinf S θ t x η Z ζ J τ X →
      (∀ (i : ℕ) (s : ℝ≥0), MeasurableSet[S.filt t s] {ω | τ i ω ≤ s}) →
      ∀ I : ℝ≥0 → Ω → ℝ, IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha ζ Z)) I →
      ∀ i : ℕ, 1 ≤ i →
        ENNReal.ofReal γ * M.girsanov S t (M.alpha ζ Z) I {ω | τ i ω < M.T} ≤
          ∫⁻ ω, ((if τ i ω < M.T ∧ τ (i + 1) ω = M.T then 1 else 0) +
            ENNReal.ofReal c * ((τ (i + 1) ω : ℝ≥0∞) - τ i ω))
            ∂(M.girsanov S t (M.alpha ζ Z) I) := by sorry
end DynPrincipalAgent.HJB
