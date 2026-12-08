-- Prove2me | Theorems.hex_a8.hex_96.Thm_DynPrincipalAgent_HJB_eq_4_17_I1_bound
-- name    : DynPrincipalAgent.HJB.eq_4_17_I1_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:00:05.266706+00:00
-- url     : https://prove2.me/theorems/a8969f39-aa89-55c5-8309-73930f63dc6b
-- title:
--   (4.17): $\mathbb E^{\theta,Z}[I_1^+]\le C(\sqrt\delta+\delta)$ in the proof of Proposition 4.2 (i)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, $0\le t<T$ and $x\le\overline L^\theta_t$, and set $\delta=\overline L^\theta_t-x$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with quitting time $\tau=\tau^{\theta;t,x,\eta,Z}$, and let $\mathbb P^{\theta,Z}$ be the associated Girsanov measure. Assume $\tau$ is an $\mathbb F^t$-stopping time. Let $g$ be any function with $|g|\le K$; it plays the role of the bounded value $u_0$ after quitting. Put
--   $$
--   I_1=\int_t^\tau\big[I^h(\theta;s,Z_s)-\eta_s\big]\,ds+g(\tau)\,\mathbf 1_{\{\tau<T\}}+C_0\,(T-t).
--   $$
--   There is a constant $C$ depending only on $T,C_0,\Lambda_0,K$ such that
--   $$
--   \mathbb E^{\theta,Z}\big[(I_1)^+\big]\le C\big(\sqrt\delta+\delta\big).
--   $$
--
--   This is the estimate $I_1\le C\sqrt\delta+\Lambda_0\delta\le C\sqrt\delta$ in the proof of Proposition 4.2 (i), estimate (4.17), at the time $\underline\tau$ at which $\overline L^\theta-X^x=\delta$. It compares the agent's contract after $\underline\tau$ with the contract $(C_0,0)$ that keeps the agent at the upper barrier. The two ingredients are the a priori estimate (2.20) and the bound $\mathbb P^{\theta,Z}(\tau<T)\le\Lambda_0\delta$.
--
--   **Formalization Note** The paper's conditional expectation at $\underline\tau$ is stated at a deterministic starting point $(t,x)$. The bound is for the positive part $(I_1)^+$, written as a lower integral of `ENNReal.ofReal`, so no integrability of $I_1$ is assumed. It implies the paper's bound on $\mathbb E^{\theta,Z}[I_1]$. The constant has the form `∀ T C₀ Λ₀ K, ∃ C`, uniform over models with these constants. The stopping-time property of the quitting time is assumed, as in `eq_4_17_quit_prob_upper`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (i), pp. 22, estimate (4.17): "I1 = E^{θ,Z}_τ[∫_τ^τ̄ (Ih(θ;s,Z_s) + C0 − η_s) ds] + C P^{θ,Z}_τ(τ̄ < T) ≤ E^{θ,Z}_τ[∫_τ^T [Λ0|Z_s| + C0 − η_s] ds] + C P(τ̄<T) ≤ C[√δ + δ] + C P(τ̄<T) ... I1 ≤ C√δ + Λ0δ ≤ C√δ".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_I1_bound : ∀ (T : ℝ≥0) (C₀ Λ₀ K : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ →
    M.A22 → M.A31 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J →
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
      (∀ s : ℝ≥0, MeasurableSet[S.filt t s] {ω | M.hitTime θ t x η Z J ω ≤ s}) →
      ∀ g : ℝ → ℝ, (∀ s, |g s| ≤ K) →
      ∫⁻ ω, ENNReal.ofReal ((∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) +
          (if M.hitTime θ t x η Z J ω < M.T then g (M.hitTime θ t x η Z J ω) else 0) +
          M.C₀ * ((M.T : ℝ) - t)) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
        ≤ ENNReal.ofReal (C * (Real.sqrt (M.Lbar θ t - x) + (M.Lbar θ t - x))) := by sorry
end DynPrincipalAgent.HJB
