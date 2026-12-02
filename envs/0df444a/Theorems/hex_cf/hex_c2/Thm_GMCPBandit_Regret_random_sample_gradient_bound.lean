-- Prove2me | Theorems.hex_cf.hex_c2.Thm_GMCPBandit_Regret_random_sample_gradient_bound
-- name    : GMCPBandit.Regret.random_sample_gradient_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:49.506033+00:00
-- url     : https://prove2.me/theorems/cfc20334-47b7-526f-9964-037bb0bd49cf
-- title:
--   Gradient concentration over random samples (EC.63): $\mathbb P\big(|\sum_{s\in\mathcal R_k(T)}f'(R_s(k)\mid X_s^\top\beta_k)X_{s,j}|\ge\tau\big)\le2e^{-\tau^2/(16m\sigma^2x_{\max}^2)}$
-- statement:
--   Consider the G-MCP-Bandit of §4 with forced-sampling parameter $t_0>0$, run on the random primitives of §3, and assume A.1 (with constants $x_{\max},s,R_{\max},\beta_{\min},b$) and A.5 (with constants $\sigma,\sigma_2,\sigma_3$). Write $f(r\mid\eta)=-\log g(r\mid\eta)$ and $f'$ for its derivative in $\eta$. Let $\mathcal R_k(T)$ be the set of random samples of decision $k$ up to time $T$, i.e. the times $s\le T$ with $V_s\le\min\{1,t_0/s\}$ and $A_s=k$.
--
--   Let $m$ satisfy $\sum_{s=1}^T\min\{1,t_0/s\}/|\mathcal K|\le m$, and let $0<\tau\le4m\sigma x_{\max}$. Then for every coordinate $j\in\{1,\dots,d\}$,
--   $$\mathbb P\Big(\Big|\sum_{s\in\mathcal R_k(T)}f'\big(R_s(k)\mid X_s^\top\beta_k\big)\,X_{s,j}\Big|\ge\tau\Big)\le2\exp\Big(-\frac{\tau^2}{16\,m\,\sigma^2x_{\max}^2}\Big).$$
--
--   The left side is $n_k$ times the $j$-th coordinate of the gradient of the empirical negative log-likelihood of the random-sample estimator, evaluated at the true parameter $\beta_k$. Each summand has mean zero by the score identity $\int f'(r\mid\eta)g(r\mid\eta)\,d\nu(r)=0$ and is bounded by $\sigma x_{\max}$. This is the gradient condition $\|\nabla\hat{\mathcal L}(\beta_k)\|_\infty\le\lambda/4$ needed by the weighted-Lasso error bound, as in step (EC.63) of the proof of Lemma EC.2.
--
--   **Formalization Note** The hypotheses are `IsGLMFamily`, `IsPrimitives`, `A1` and `A5`. The probability is `P.real`, and $f'$ is `deriv (fun η => negLogDens g r η)`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec10, (EC.63) in the proof of Lemma EC.2 (gradient of the empirical loss at the true parameter), applied to the random samples of Proposition 4 / Lemma EC.9 (p. ec18)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Gradient concentration at the true parameter** (the score step (EC.63) of Lemma EC.2, for the
random samples of decision `k`, without conditioning on the random sample set). Under A.1 and A.5,
for every coordinate `j`, if `∑_{s=1}^T min(1, t₀/s)/K ≤ m` and `0 < τ ≤ 4mσx_max`, then
`ℙ(|∑_{s∈ℛ_k(T)} f'(R_s(k) | X_sᵀβ_k) X_{s,j}| ≥ τ) ≤ 2 exp(−τ²/(16 m (σ x_max)²))`. -/
theorem random_sample_gradient_bound {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * (σ * xmax)) (j : Fin d) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω j|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * (σ * xmax) ^ 2))) := by sorry

end GMCPBandit.Regret
