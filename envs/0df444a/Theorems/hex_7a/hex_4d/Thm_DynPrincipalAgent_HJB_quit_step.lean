-- Prove2me | Theorems.hex_7a.hex_4d.Thm_DynPrincipalAgent_HJB_quit_step
-- name    : DynPrincipalAgent.HJB.quit_step
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T02:41:07.420858+00:00
-- url     : https://prove2.me/theorems/7a4da78e-9bdd-57db-980d-eed08ce0ef55
-- title:
--   One-agent quitting estimate: $\gamma P^{\zeta,Z}(\tau_i<T)\le E^{\zeta,Z}[1_{\tau_i<T=\tau_{i+1}}+c(\tau_{i+1}-\tau_i)]$
-- statement:
--   One-agent estimate behind Proposition 6.1 (i): each agent who is hired before $T$ quits with probability bounded away from one, up to the time he spends in office.
--
--   Let Assumptions 2.2 and 3.1 hold. Fix $\theta\in\Theta$, $(t,x)\in D_\theta$ and $(\eta,Z,\zeta)\in\mathcal A^{\infty,\theta}_{t,x}$ with associated quitting sequence $(\{\tau_i\}_{i\ge0},\mathcal X)$ as in (5.8). Let $\mathbb P^{\zeta,Z}$ be the Girsanov measure of $\alpha_s=I^h(\zeta_s;s,Z_s)$ on $[t,T]$. Then there are constants $\gamma>0$ and $c\ge0$, depending only on $T$, $C_0$, $\Lambda_0$ and $\Lambda_1$, such that for every $i\ge1$
--   $$
--   \gamma\,\mathbb P^{\zeta,Z}(\tau_i<T)\;\le\;\mathbb E^{\zeta,Z}\Big[\mathbf 1_{\{\tau_i<T,\ \tau_{i+1}=T\}}+c\,(\tau_{i+1}-\tau_i)\Big].
--   $$
--
--   This is the inequality that the proof of Proposition 6.1 (i) (Appendix, p. 45) sums over $i=1,\dots,n$. Summing gives $n\gamma\,\mathbb P^{\zeta,Z}(\tau_n<T)\le 1+cT$, hence $\mathbb P^{\zeta,Z}(\tau_n<T)\le C/n$. The source's own derivation bounds $\mathbb E^{\zeta,Z}[(\mathcal X_{T-}-\underline L_T)\mathbf 1_{\{\tau_{i+1}=T>\tau_i\}}]$ by a constant, "noting that $\underline L$ and $\mathcal X$ are uniformly bounded". Elements of $\mathcal A^{\infty,\theta}_{t,x}$ carry no terminal constraint, however, so $\mathcal X$ is only bounded below. The present statement is the bounded form of that step. Here the jump $R^{\zeta_{\tau_i}}_{\tau_i}-\underline L^{\zeta_{\tau_i}}_{\tau_i}=c^{\zeta_{\tau_i}}_{\tau_i}\ge 1/\Lambda_0$ at each rehiring is measured through the bounded function $u\mapsto 1-e^{-\lambda u}$ with $\lambda=\Lambda_0^{-3}$. Under $\mathbb P^{\zeta,Z}$ this function of the distance to the lower barrier has drift bounded below by $-c$, because $h(I^h(z))\ge z^2/(2\Lambda_0^3)$ and $\underline L$ is $\Lambda_1$-Lipschitz.
--
--   **Formalization Note** The right-hand side is a lower Lebesgue integral in $[0,\infty]$; $\tau_i$ takes values in $\mathbb R_{\ge0}$, and $\tau_{i+1}-\tau_i$ is truncated subtraction in $[0,\infty]$. Here $\mathbb P^{\zeta,Z}$ is `M.girsanov S t (M.alpha ζ Z) I`, with $I$ the Itô integral of $\alpha\mathbf 1_{[t,T]}$.
-- source:
--   Zhang–Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, Proof of Proposition 6.1 (i), p. 45 (the per-agent inequality before the summation over i), stated in bounded form; uses Assumption 3.1 (i),(iii) (p. 12) and the quitting sequence (5.8) (p. 29).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem quit_step : ∀ (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ), ∃ γ c : ℝ, 0 < γ ∧ 0 ≤ c ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      ((t : ℝ), x) ∈ M.D θ →
      ∀ (η Z : ℝ≥0 → Ω → ℝ) (ζ : ℝ≥0 → Ω → Θ) (J : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
        (X : ℝ≥0 → Ω → ℝ), M.InAinf S θ t x η Z ζ J τ X →
      ∀ I : ℝ≥0 → Ω → ℝ, IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha ζ Z)) I →
      ∀ i : ℕ, 1 ≤ i →
        ENNReal.ofReal γ * M.girsanov S t (M.alpha ζ Z) I {ω | τ i ω < M.T} ≤
          ∫⁻ ω, ((if τ i ω < M.T ∧ τ (i + 1) ω = M.T then 1 else 0) +
            ENNReal.ofReal c * ((τ (i + 1) ω : ℝ≥0∞) - τ i ω))
            ∂(M.girsanov S t (M.alpha ζ Z) I) := by sorry
end DynPrincipalAgent.HJB
