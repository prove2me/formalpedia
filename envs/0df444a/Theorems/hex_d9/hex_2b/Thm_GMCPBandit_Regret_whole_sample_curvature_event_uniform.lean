-- Prove2me | Theorems.hex_d9.hex_2b.Thm_GMCPBandit_Regret_whole_sample_curvature_event_uniform
-- name    : GMCPBandit.Regret.whole_sample_curvature_event_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:33:56.212153+00:00
-- url     : https://prove2.me/theorems/d92b3d5b-b24c-54f6-b0b5-d511d39632a2
-- title:
--   Uniform restricted curvature of the all-rounds Hessian on $U_k$, with a net size $N$ independent of the probability space
-- statement:
--   Assume A.1 and A.5, fix an index set $\mathcal S\subseteq\{1,\dots,d\}$, real numbers $\kappa'$ and $\delta$ with $0<\delta\le\sigma_2x_{\max}^2$, and a threshold $h$. Then there is an integer $N$, depending only on $d$, $b$, $\delta$, $\sigma_3$ and $x_{\max}$, with the following property.
--
--   Consider any realization of the random primitives of the G-MCP-Bandit: i.i.d. covariates $X_s\sim\mathcal P_x$ and potential rewards $R_s(k)$ with conditional density $g(\cdot\mid X_s^\top\beta_k)$, $s\ge1$. Let $k$ be a decision whose region $U_k$ is measurable, and suppose that for every feasible $\xi$ ($\|\xi\|_1\le b$) and every $u$ in the cone $\|u_{\mathcal S^c}\|_1\le3\|u_{\mathcal S}\|_1$,
--   $$
--   \kappa'\,\|u_{\mathcal S}\|_1^2\ \le\ \mathcal P_x(U_k)\;u^\top\mathbb E[\nabla^2\mathcal L(\xi)]\,u .
--   $$
--   Then for every $T\ge1$, with probability at least
--   $$
--   1-2N\exp\Big(-\frac{T\delta^2}{16(\sigma_2x_{\max}^2)^2}\Big),
--   $$
--   every feasible $\xi$ and every $u$ in the cone satisfy
--   $$
--   (\kappa'-17\delta)\,\|u_{\mathcal S}\|_1^2\,T\ \le\ \sum_{s=1}^T\mathbf 1\{X_s\in U_k\}\,f''\big(R_s(k)\mid X_s^\top\xi\big)\,(X_s^\top u)^2 .
--   $$
--
--   This is the curvature part of Lemma EC.9 (Lemma EC.4 with the Hoeffding bounds (EC.120)–(EC.123)) for the full stream of rounds. It strengthens `whole_sample_curvature_event` by making $N$ uniform: the constant in the final regret bound of Theorem 1 must not depend on the probability space carrying the primitives, and this version provides that.
--
--   **Formalization Note** $N$ is $d^2$ times the size of an $\eta$-net of the $\ell_1$-ball of radius $b$ (`l1_ball_net`) with $\eta=\delta/(16\sigma_3x_{\max}^3)$. The net is chosen before any probabilistic object is introduced, so the bound holds for every probability space in the universe `u`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec27–ec29, Lemma EC.9 and its proof ((EC.119)–(EC.123)); Lemma EC.4 (p. ec11); A.4 (p. 9)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

/-- **Restricted curvature of the all-rounds sample Hessian on `U_k`, with a model-independent constant**
(Lemma EC.9's curvature step). Same as `whole_sample_curvature_event`, but the integer `N` is chosen before
the probability space, the primitives, the decision `k` and the horizon `T`, so it depends only on
`d`, `b`, `δ`, `σ₃`, `x_max`. -/
theorem whole_sample_curvature_event_uniform {d K : ℕ} (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h σ σ2 σ3 : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (S : Finset (Fin d)) (κ' : ℝ) (δ : ℝ) (hδ : 0 < δ) (hδM : δ ≤ σ2 * xmax ^ 2) :
    ∃ N : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ k : Fin K, MeasurableSet (optRegion 𝒳 ν g β h k) →
    (∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ' * l1 (restrictTo S u) ^ 2 ≤
        (PX (optRegion 𝒳 ν g β h k)).toReal * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u)) →
    ∀ T : ℕ, 1 ≤ T →
      P.real {ω | ¬ ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
        l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
        (κ' - 17 * δ) * l1 (restrictTo S u) ^ 2 * T ≤
          ∑ s ∈ Finset.Icc 1 T, (optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) *
              (X s ω ⬝ᵥ u) ^ 2} ≤
        N * (2 * Real.exp (-((T : ℝ) * δ ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2)))) := by sorry

end GMCPBandit.Regret
