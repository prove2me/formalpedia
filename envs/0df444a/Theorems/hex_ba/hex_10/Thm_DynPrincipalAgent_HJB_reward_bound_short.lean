-- Prove2me | Theorems.hex_ba.hex_10.Thm_DynPrincipalAgent_HJB_reward_bound_short
-- name    : DynPrincipalAgent.HJB.reward_bound_short
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:23:12.651248+00:00
-- url     : https://prove2.me/theorems/ba10c98a-df93-54d8-af1c-65239af93578
-- title:
--   Prop. 2.8, Step 1: $\mathbb E^{\theta,Z}\int_t^s|I^h-\eta|\,dr\le C\sqrt{(s-t)(\overline L_t-x+T-t-x)}$
-- statement:
--   Let Assumption 2.2 hold. There is a constant $C>0$, depending only on $T$, $C_0$ and $\Lambda_0$, with the following property. Let $\theta$ be a type, $t\in[0,T)$, $x\le\overline L^\theta_t$, and let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ be an admissible contract. Then for every $s\in(t,T]$
--   $$\mathbb E^{\theta,Z}\Big[\int_t^s\big|I^h(\theta;r,Z_r)-\eta_r\big|\,dr\Big]\le C\sqrt{(s-t)\,\big(\overline L^\theta_t-x+T-t-x\big)} .$$
--   Here $\mathbb E^{\theta,Z}$ is the expectation under the Girsanov measure $\mathbb P^{\theta,Z}$.
--
--   This is the estimate of Step 1 in the proof of Proposition 2.8. With $t=0$, $s=\delta$ and $x=Y_0\ge R^\theta_0$ it reads
--   $$\mathbb E^{\theta,Z}\Big[\int_0^\delta\big(I^h(\theta;r,Z_r)-\eta_r\big)dr\Big]\le C\sqrt\delta .$$
--   So the principal's reward over a period of length $\delta$ is $O(\sqrt\delta)$, uniformly over admissible contracts. For $s=T$ it reduces to `principal_reward_bound`.
--
--   **Formalization Note** The expectation is written as an iterated lower Lebesgue integral under `M.girsanov`, with the Itô integral $I$ of $I^h(\theta;\cdot,Z)$ supplied as a hypothesis, as in `lemma_2_5`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Proposition 2.8, Step 1, p. 39 (E^{θ,Z}[∫_0^δ (C|Z_s| + |η_s|) ds] ≤ C√δ (E^{θ,Z}[∫_0^T (|Z_s|² + |η_s|²) ds])^{1/2} ≤ C√δ (L̄_0 − Y_0 + T − Y_0)^{1/2}, via (2.12) and (2.19)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem reward_bound_short (T : ℝ≥0) (C₀ Λ₀ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
      ∀ s : ℝ, (t : ℝ) < s → s ≤ M.T →
        ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) s,
            ENNReal.ofReal |M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω|
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * Real.sqrt ((s - t) *
              (M.Lbar θ t - x + ((M.T : ℝ) - t - x)))) := by sorry
end DynPrincipalAgent.HJB
