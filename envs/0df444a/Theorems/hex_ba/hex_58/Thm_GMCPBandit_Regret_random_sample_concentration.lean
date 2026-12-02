-- Prove2me | Theorems.hex_ba.hex_58.Thm_GMCPBandit_Regret_random_sample_concentration
-- name    : GMCPBandit.Regret.random_sample_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:19:20.300166+00:00
-- url     : https://prove2.me/theorems/ba58b00d-c449-44bb-8657-60ca0d827a19
-- title:
--   Concentration of random-sample sums: $\mathbb P\big(|\sum_{s\in\mathcal R_k(T)}(\varphi(X_s,R_s(k))-\mathbb E\varphi)|\ge\tau\big)\le2e^{-\tau^2/(16mM^2)}$
-- statement:
--   Consider the G-MCP-Bandit of §4 with forced-sampling parameter $t_0>0$, run on the random primitives of §3: covariates $X_s\sim\mathcal P_x$, potential rewards $R_s(k)$ with density $g(\cdot\mid x^\top\beta_k)$ with respect to $\nu$, and independent exploration coins $V_s\sim\mathrm{Unif}[0,1]$ and $A_s\sim\mathrm{Unif}(\mathcal K)$, all independent across times. Let $\mathcal R_k(T)$ be the set of random samples of decision $k$ up to time $T$, i.e. the times $s\le T$ with $V_s\le\min\{1,t_0/s\}$ and $A_s=k$.
--
--   Let $\varphi:\mathbb R^d\times\mathbb R\to\mathbb R$ be measurable with $|\varphi|\le M$ for some $M>0$, and write
--   $$\bar\varphi_k=\int\Big(\int\varphi(x,r)\,g(r\mid x^\top\beta_k)\,d\nu(r)\Big)\,d\mathcal P_x(x)$$
--   for the mean of $\varphi(X_s,R_s(k))$. Let $m$ satisfy $\sum_{s=1}^T\min\{1,t_0/s\}/|\mathcal K|\le m$, and let $0<\tau\le4mM$. Then
--   $$\mathbb P\Big(\Big|\sum_{s\in\mathcal R_k(T)}\big(\varphi(X_s,R_s(k))-\bar\varphi_k\big)\Big|\ge\tau\Big)\le2\exp\Big(-\frac{\tau^2}{16\,m\,M^2}\Big).$$
--
--   This is the concentration step used for the random-sample estimator of decision $k$. With $\varphi(x,r)=f'(r\mid x^\top\beta_k)\,x_i$ it controls the gradient coordinates (EC.63). With $\varphi(x,r)=\mathbf 1\{x\in U_k\}f''(r\mid x^\top\beta)x_ix_l$ it controls the sample-Hessian entries (EC.120)–(EC.123). Only the expected number $m=O(t_0\log T/|\mathcal K|)$ of random samples enters the exponent. The sum runs over the random times directly, so no conditioning on $\mathcal R_k(T)$ is needed.
--
--   **Formalization Note** The hypotheses are `IsGLMFamily` and `IsPrimitives`; the random-sample set is `randomSet t0 V A k T` from the algorithm definitions, and the probability is `P.real`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec10 (EC.63) and ec19 (EC.120)–(EC.123): concentration of gradient and Hessian entries over the random samples of decision k (Lemma EC.2 / Proposition 4)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Concentration over the random samples of decision `k`** (the Hoeffding steps (EC.63) and
(EC.120)–(EC.123), stated without conditioning on the random sample set). For a bounded measurable
`φ` with `|φ| ≤ M`, if `∑_{s=1}^T min(1, t₀/s)/K ≤ m` and `0 < τ ≤ 4mM`, then the centred sum of
`φ(X_s, R_s(k))` over the random samples of `k` up to time `T` exceeds `τ` in absolute value with
probability at most `2 exp(−τ²/(16 m M²))`. -/
theorem random_sample_concentration {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (k : Fin K) (t0 : ℝ) (ht0 : 0 < t0) (φ : (Fin d → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (M : ℝ)
    (hM0 : 0 < M) (hM : ∀ p, |φ p| ≤ M) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * M) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        (φ (X s ω, R s ω k) - ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) := by sorry

end GMCPBandit.Regret
