-- Prove2me | Theorems.hex_ae.hex_73.Thm_GMCPBandit_Regret_whole_sample_hessian_entry
-- name    : GMCPBandit.Regret.whole_sample_hessian_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:57:52.065694+00:00
-- url     : https://prove2.me/theorems/ae734195-85b1-5364-9439-7f98a2812515
-- title:
--   Concentration of an all-rounds restricted Hessian entry around $T\,\mathcal P_x(U_k)\,\mathbb E[\nabla^2\mathcal L(\xi)]_{il}$
-- statement:
--   Assume A.1 and A.5 and consider the random primitives of the G-MCP-Bandit: i.i.d. covariates $X_s\sim\mathcal P_x$ and potential rewards $R_s(k)$ with conditional density $g(\cdot\mid X_s^\top\beta_k)$. Fix a decision $k$ whose region $U_k=\{x\in\mathcal X:\mathbb E[R_k\mid x]>\max_{j\ne k}\mathbb E[R_j\mid x]+h\}$ is measurable, a point $\xi$ with $\|\xi\|_1\le b$ and indices $i,l$. Write $f''(r\mid\eta)$ for the second derivative of $\eta\mapsto f(r\mid\eta)=-\log g(r\mid\eta)$, and $\mathbb E[\nabla^2\mathcal L(\xi)]$ for the expected Hessian of A.4 (conditional on $X\in U_k$). Then for every horizon $T$ and every $0<\tau\le4T\sigma_2x_{\max}^2$,
--   $$
--   \mathbb P\Big(\Big|\sum_{s=1}^T\Big(\mathbf 1\{X_s\in U_k\}f''\big(R_s(k)\mid X_s^\top\xi\big)X_{s,i}X_{s,l}-\mathcal P_x(U_k)\,\mathbb E[\nabla^2\mathcal L(\xi)]_{il}\Big)\Big|\ge\tau\Big)\le2\exp\Big(-\frac{\tau^2}{16\,T\,(\sigma_2x_{\max}^2)^2}\Big).
--   $$
--
--   This is the entrywise Hoeffding step (EC.120)–(EC.123) of Lemma EC.9, applied to the stream of all rounds rather than to an i.i.d. sample of fixed size. With a union bound over a net of the $\ell_1$-ball and over the $d^2$ entries, and the deterministic step `sample_curvature_from_net`, it gives with high probability a restricted curvature bound for the all-rounds Hessian restricted to $U_k$, uniformly over the feasible set. `whole_curvature_transfer` then transfers that bound to the whole sample $\mathcal W_k(t)$ of the policy.
--
--   **Formalization Note** The summand is bounded by $\sigma_2x_{\max}^2$, because $0\le f''<\sigma_2$ on $|\eta|\le bx_{\max}$ (A.5 and convexity) and $\|x\|_\infty\le x_{\max}$ on $\mathcal X$ (A.1). Its mean is identified with $\mathcal P_x(U_k)\,\mathbb E[\nabla^2\mathcal L(\xi)]_{il}$ through the conditional density of the reward. The bound is `whole_sample_concentration` with $M=\sigma_2x_{\max}^2$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec27–ec29, proof of Lemma EC.9, (EC.120)–(EC.123); A.4 (p. 9) for E[∇²L(ξ)]

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Concentration of an all-rounds sample-Hessian entry restricted to `U_k`** (the Hoeffding steps
(EC.120)–(EC.123) of Lemma EC.9, for the full stream of covariate–reward pairs and a fixed point `ξ`).
Under A.1 and A.5, for `‖ξ‖₁ ≤ b`, entries `(i, l)` and `0 < τ ≤ 4Tσ₂x_max²`, the sum over
`s = 1, …, T` of `1{X_s ∈ U_k} f''(R_s(k) | X_sᵀξ) X_{s,i} X_{s,l} − 𝒫_x(U_k) 𝔼[∇²ℒ(ξ)]_{il}` exceeds `τ`
in absolute value with probability at most `2 exp(−τ²/(16 T (σ₂ x_max²)²))`. -/
theorem whole_sample_hessian_entry {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (hU : MeasurableSet (optRegion 𝒳 ν g β h k)) (ξ : Fin d → ℝ) (hξ : l1 ξ ≤ b) (i l : Fin d) (T : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * T * (σ2 * xmax ^ 2)) :
    P.real {ω | τ ≤ |∑ s ∈ Finset.Icc 1 T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ i l)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * T * (σ2 * xmax ^ 2) ^ 2))) := by sorry

end GMCPBandit.Regret
