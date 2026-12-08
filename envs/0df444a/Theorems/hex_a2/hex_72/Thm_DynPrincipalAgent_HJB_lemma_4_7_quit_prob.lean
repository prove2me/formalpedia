-- Prove2me | Theorems.hex_a2.hex_72.Thm_DynPrincipalAgent_HJB_lemma_4_7_quit_prob
-- name    : DynPrincipalAgent.HJB.lemma_4_7_quit_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:31:04.258263+00:00
-- url     : https://prove2.me/theorems/a2721406-87af-52d8-8aea-fc5f4268f89b
-- title:
--   Lemma 4.7 (proof): $\mathbb P^{\theta,1}(\tau^{\theta;t,x,C_0,1}>t+\delta)\le C\sqrt\delta$ near the lower barrier
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, and let $t\ge0$, $0<\delta\le1$ with $t+\delta\le T$. Let $x\le \underline L^\theta_t+\delta$. Consider the constant contract $(\eta,Z)\equiv(C_0,1)$ started at $(t,x)$, with forward continuation utility
--   $$
--   X_s=x-\int_t^s\big[f(\theta;r,C_0)+\tilde H(\theta;r,1)\big]\,dr+(B_s-B_t),
--   $$
--   and let $\tau=\tau^{\theta;t,x,C_0,1}=\inf\{s\in[t,T]: X_s\le \underline L^\theta_s\}$ be the agent's quitting time ($\tau=T$ if no such $s$). Let $\mathbb P^{\theta,1}$ be the Girsanov measure of the effort $I^h(\theta;\cdot,1)$, with $d\mathbb P^{\theta,1}/d\mathbb P=\exp\big(\int_t^T\alpha_s\,dB_s-\frac12\int_t^T\alpha_s^2ds\big)$, $\alpha_s=I^h(\theta;s,1)$. Then
--   $$
--   \mathbb P^{\theta,1}\big(\tau>t+\delta\big)\ \le\ \Big(2(1+\Lambda_1+3\Lambda_0)+2e^{2\Lambda_0^2}\Big)\sqrt\delta .
--   $$
--
--   This is the final estimate in the proof of Lemma 4.7. On $\{\tau>t+\delta\}$ the utility stays above the barrier on $[t,t+\delta]$. Because $x-\underline L^\theta_s\le(1+\Lambda_1)\delta$ and the drift is bounded, $B^{\theta,1}_s-B^{\theta,1}_t>-C\delta$ on $[t,t+\delta]$. The Girsanov small-ball bound then gives $C\sqrt\delta$. In the paper this yields $u_0(t)-J_1(\theta;t,x,\eta,Z)\le C\rho_0(\delta)$.
--
--   **Formalization Note** The constant is written as $2\big((1+\Lambda_1+2\Lambda_0)+\Lambda_0\big)+2e^{2\Lambda_0^2}$, which is the small-ball constant with $K=1+\Lambda_1+2\Lambda_0$. The quitting time is `hitTime`, the first hitting time of $X-\underline L^\theta\le0$ on $[t,T]$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7, p. 21; proof in Appendix, pp. 42-43 ("by considering the two cases {τ ≤ t+δ} and {τ > t+δ} ... P^{θ,1}(τ > t+δ) ≤ P^{θ,1}(inf_{t≤s≤t+δ}[X_s − L_s] > 0) ≤ P^{θ,1}(inf[B^{θ,1}_s − B^{θ,1}_t] > −Cδ) ≤ C√δ").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_quit_prob {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (x : ℝ) (hx : x ≤ M.Lund θ t + δ) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | t + δ < M.hitTime θ t x (fun _ _ => M.C₀) (fun _ _ => 1) S.B ω}
      ≤ ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀)
          + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) := by sorry
end DynPrincipalAgent.HJB
