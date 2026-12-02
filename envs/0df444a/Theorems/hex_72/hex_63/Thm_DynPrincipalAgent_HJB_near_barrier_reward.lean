-- Prove2me | Theorems.hex_72.hex_63.Thm_DynPrincipalAgent_HJB_near_barrier_reward
-- name    : DynPrincipalAgent.HJB.near_barrier_reward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:17:21.307153+00:00
-- url     : https://prove2.me/theorems/7263e5e9-ac9e-5f5d-9c08-16edb9890d60
-- title:
--   Prop. 2.8, Case 1: $\mathbb E^{\theta,Z}\int_t^T(|I^h|+C_0-\eta)\,ds\le C(\sqrt{\overline L_t-x}+\overline L_t-x)$
-- statement:
--   Let Assumption 2.2 hold. There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, with the following property. Let $\theta$ be a type, $t\in[0,T)$, $x\le\overline L^\theta_t$, and let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ be an admissible contract. Then
--   $$\mathbb E^{\theta,Z}\Big[\int_t^T\Big(\big|I^h(\theta;s,Z_s)\big|+C_0-\eta_s\Big)ds\Big]\le C\Big(\sqrt{\overline L^\theta_t-x}+\big(\overline L^\theta_t-x\big)\Big).$$
--   Here $\mathbb E^{\theta,Z}$ is the expectation under the Girsanov measure $\mathbb P^{\theta,Z}$ induced by the agent's optimal effort $I^h(\theta;\cdot,Z)$.
--
--   This is the estimate used in Case 1 of the proof of Proposition 2.8. Since $I^h-\eta\le|I^h|+C_0-\eta-C_0$, it gives
--   $$J^P(\theta;t,\eta)\le-C_0(T-t)+C\Big(\sqrt{\overline L^\theta_t-x}+\big(\overline L^\theta_t-x\big)\Big).$$
--   So a contract that starts close to the upper barrier $\overline L^\theta_t$ yields the principal essentially the reward $-C_0(T-t)$ of the constant contract $\eta\equiv C_0$. At $x=\overline L^\theta_t$ the left side vanishes.
--
--   **Formalization Note** The expectation of the nonnegative integrand is written as an iterated lower Lebesgue integral under `M.girsanov` (the Girsanov measure $\mathbb P^{\theta,Z}$, with the Itô integral $I$ of $I^h(\theta;\cdot,Z)$ supplied as a hypothesis, as in `lemma_2_5`).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Proposition 2.8, Step 2, Case 1, p. 40 (the bound E^{θ,Z}[∫(C|Z_s| + C0 − η_s)ds] ≤ C[√(L̄_δ − Y_δ) + L̄_δ − Y_δ], via (2.12), (2.19), (2.24)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem near_barrier_reward (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal (|M.Ih θ r (Z r.toNNReal ω)| + (M.C₀ - η r.toNNReal ω))
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * (Real.sqrt (M.Lbar θ t - x) + (M.Lbar θ t - x))) := by sorry
end DynPrincipalAgent.HJB
