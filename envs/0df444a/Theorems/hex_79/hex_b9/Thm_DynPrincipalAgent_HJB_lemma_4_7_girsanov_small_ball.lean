-- Prove2me | Theorems.hex_79.hex_b9.Thm_DynPrincipalAgent_HJB_lemma_4_7_girsanov_small_ball
-- name    : DynPrincipalAgent.HJB.lemma_4_7_girsanov_small_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:21:15.698021+00:00
-- url     : https://prove2.me/theorems/79b9dd1b-c8f0-5e05-b40f-041fc0e07c6b
-- title:
--   Lemma 4.7 (proof): $\mathbb P^{\theta,1}(\inf_{[t,t+\delta]}[B^{\theta,1}_s-B^{\theta,1}_t]>-K\delta)\le C\sqrt\delta$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and let $0\le t$, $0<\delta\le 1$ with $t+\delta\le T$. Consider the constant sensitivity $Z\equiv 1$, with effort $\alpha_s=I^h(\theta;s,1)$. Let $I$ be the Itô integral $\int_t^\cdot\alpha_s\,dB_s$, and let
--   $$
--   \frac{d\mathbb P^{\theta,1}}{d\mathbb P}=\exp\Big(\int_t^T\alpha_s\,dB_s-\frac12\int_t^T\alpha_s^2\,ds\Big)
--   $$
--   be the corresponding Girsanov measure. Then for every $K\ge0$,
--   $$
--   \mathbb P^{\theta,1}\Big(\inf_{t\le s\le t+\delta}\Big[B_s-B_t-\int_t^s I^h(\theta;r,1)\,dr\Big]>-K\delta\Big)\ \le\ \Big(2(K+\Lambda_0)+2e^{2\Lambda_0^2}\Big)\sqrt\delta .
--   $$
--
--   This is the probability estimate in the proof of Lemma 4.7: $\mathbb P^{\theta,1}\big(\inf_{t\le s\le t+\delta}[B^{\theta,1}_s-B^{\theta,1}_t]>-C\delta\big)\le C\sqrt\delta$, where $B^{\theta,1}=B-\int I^h(\theta;r,1)\,dr$. It shows that the agent offered the contract $(C_0,1)$ near the lower barrier quits within time $\delta$ with probability at least $1-C\sqrt\delta$. This gives the bound $u_0(t)-J_1\le C\rho_0(\delta)$ of Lemma 4.7.
--
--   **Formalization Note** The statement is proved without the Girsanov theorem for $B^{\theta,1}$. The density is split at $t+\delta$. The factor on $[t+\delta,T]$ has conditional mean one. The factor on $[t,t+\delta]$ is at most $2$ outside a set controlled by the exponential moment of order $p=2/\sqrt\delta$, and the Brownian small-ball bound applies to the rest. The event is written with $\forall s\in[t,t+\delta]$ and a strict inequality, which is the paper's infimum condition up to its attainment.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7, p. 21; proof in Appendix, pp. 42-43 ("u0(t) − J1 ≤ Cρ0(δ) + P^{θ,1}(inf_{t≤s≤t+δ}[B^{θ,1}_s − B^{θ,1}_t] > −Cδ) ≤ Cρ0(δ) + C√δ").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_girsanov_small_ball {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t δ : ℝ≥0)
    (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I) (K : ℝ) (hK : 0 ≤ K) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal ((2 * (K + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) := by sorry
end DynPrincipalAgent.HJB
