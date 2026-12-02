-- Prove2me | Theorems.hex_d6.hex_fe.Thm_GMCPBandit_Regret_whole_sample_curvature_event
-- name    : GMCPBandit.Regret.whole_sample_curvature_event
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:01:46.644065+00:00
-- url     : https://prove2.me/theorems/d6fe3681-3663-5268-a5ae-6bab49176751
-- title:
--   Uniform restricted curvature of the all-rounds Hessian on $U_k$, except with probability $Ne^{-cT}$
-- statement:
--   Assume A.1 and A.5 and consider the random primitives of the G-MCP-Bandit: i.i.d. covariates $X_s\sim\mathcal P_x$ and potential rewards $R_s(k)$ with conditional density $g(\cdot\mid X_s^\top\beta_k)$, $s\ge1$. Fix a decision $k$ with measurable region $U_k$ (A.3), an index set $\mathcal S\subseteq\{1,\dots,d\}$, and $\kappa'\in\mathbb R$ such that for every feasible $\xi$ ($\|\xi\|_1\le b$) and every $u$ in the cone $\|u_{\mathcal S^c}\|_1\le3\|u_{\mathcal S}\|_1$,
--   $$
--   \kappa'\,\|u_{\mathcal S}\|_1^2\ \le\ \mathcal P_x(U_k)\;u^\top\mathbb E[\nabla^2\mathcal L(\xi)]\,u ,
--   $$
--   where $\mathbb E[\nabla^2\mathcal L(\xi)]$ is the expected Hessian of A.4 conditional on $X\in U_k$. (For $k\in\mathcal K_o$, A.3 and A.4 give this with $\mathcal S=\mathcal S_k$ and $\kappa'=p^*\kappa/s$.) Let $0<\delta\le\sigma_2x_{\max}^2$.
--
--   Then there is an integer $N$, independent of $T$, such that for every $T\ge1$, with probability at least
--   $$
--   1-2N\exp\Big(-\frac{T\delta^2}{16(\sigma_2x_{\max}^2)^2}\Big),
--   $$
--   every feasible $\xi$ and every $u$ in the cone satisfy
--   $$
--   (\kappa'-17\delta)\,\|u_{\mathcal S}\|_1^2\,T\ \le\ \sum_{s=1}^T\mathbf 1\{X_s\in U_k\}\,f''\big(R_s(k)\mid X_s^\top\xi\big)\,(X_s^\top u)^2 .
--   $$
--
--   This is the curvature part of Lemma EC.9 (Lemma EC.4 together with the Hoeffding bounds (EC.120)–(EC.123)), stated for the full stream of rounds and uniformly over the feasible set. In the analysis of the whole-sample estimator it provides the all-rounds curvature on $U_k$. `whole_curvature_transfer` then converts it into the restricted curvature of the loss on the policy's whole sample $\mathcal W_k(t)$, after discounting the rounds in which a covariate of $U_k$ was not assigned to $k$. The failure probability is exponentially small in $T$, so it is summable over the horizon.
--
--   **Formalization Note** $N$ is $d^2$ times the size of an $\eta$-net of the $\ell_1$-ball of radius $b$ (`l1_ball_net`) with $\eta=\delta/(16\sigma_3x_{\max}^3)$. The proof takes a union bound of `whole_sample_hessian_entry` with $\tau=\delta T$ over the net and the entries. On the complementary event, the deterministic step `sample_curvature_from_net` applies to the data $(\mathbf 1\{X_s\in U_k\}X_s,R_s(k))$, using that $f''$ is nonnegative (convexity, A.5) and $\sigma_3$-Lipschitz on $|\eta|\le bx_{\max}$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec27–ec29, Lemma EC.9 and its proof ((EC.119)–(EC.123)); Lemma EC.4 (p. ec11); A.4 (p. 9)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Restricted curvature of the all-rounds sample Hessian on `U_k`, uniformly over the feasible set**
(Lemma EC.9's curvature step — Lemma EC.4 with Hoeffding and a net — for the full stream of rounds).
Under A.1 and A.5, if the restricted expected Hessian satisfies
`κ' ‖u_S‖₁² ≤ 𝒫_x(U_k) uᵀ𝔼[∇²ℒ(ξ)]u` on the feasible set and the cone, then for every
`0 < δ ≤ σ₂x_max²` there is `N` such that for every `T ≥ 1`, except with probability
`N · 2 exp(−Tδ²/(16(σ₂x_max²)²))`, every feasible `ξ` and every `u` in the cone satisfy
`(κ' − 17δ) ‖u_S‖₁² T ≤ ∑_{s=1}^T 1{X_s ∈ U_k} f''(R_s(k) | X_sᵀξ) (X_sᵀu)²`. -/
theorem whole_sample_curvature_event {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (hU : MeasurableSet (optRegion 𝒳 ν g β h k)) (S : Finset (Fin d)) (κ' : ℝ)
    (hRE : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ' * l1 (restrictTo S u) ^ 2 ≤
        (PX (optRegion 𝒳 ν g β h k)).toReal * (u ⬝ᵥ (condHessian 𝒳 PX ν g β h k ξ).mulVec u))
    (δ : ℝ) (hδ : 0 < δ) (hδM : δ ≤ σ2 * xmax ^ 2) :
    ∃ N : ℕ, ∀ T : ℕ, 1 ≤ T →
      P.real {ω | ¬ ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
        l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
        (κ' - 17 * δ) * l1 (restrictTo S u) ^ 2 * T ≤
          ∑ s ∈ Finset.Icc 1 T, (optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) *
              (X s ω ⬝ᵥ u) ^ 2} ≤
        N * (2 * Real.exp (-((T : ℝ) * δ ^ 2 / (16 * (σ2 * xmax ^ 2) ^ 2)))) := by sorry

end GMCPBandit.Regret
