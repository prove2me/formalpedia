-- Prove2me | Theorems.hex_c1.hex_cc.Thm_GMCPBandit_Regret_whole_sample_concentration
-- name    : GMCPBandit.Regret.whole_sample_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:55:28.522314+00:00
-- url     : https://prove2.me/theorems/c1ccd701-430a-53ae-8309-1e1dc2d8dff2
-- title:
--   Hoeffding bound for bounded functions of the covariate–reward pairs over all rounds $1,\dots,T$
-- statement:
--   Consider the random primitives of the G-MCP-Bandit (§3): i.i.d. covariates $X_s\sim\mathcal P_x$ and potential rewards $R_s(k)$ whose conditional density given $X_s=x$ is $g(\cdot\mid x^\top\beta_k)$ with respect to $\nu$, independent across rounds $s\ge1$. Let $\varphi(x,r)$ be a measurable function with $|\varphi|\le M$ for some $M>0$, and write
--   $$
--   \bar\varphi_k=\int\!\!\int\varphi(x,r)\,g(r\mid x^\top\beta_k)\,d\nu(r)\,d\mathcal P_x(x)=\mathbb E\,\varphi(X_s,R_s(k)).
--   $$
--   Then for every decision $k$, every horizon $T$ and every $0<\tau\le4TM$,
--   $$
--   \mathbb P\Big(\Big|\sum_{s=1}^T\big(\varphi(X_s,R_s(k))-\bar\varphi_k\big)\Big|\ge\tau\Big)\ \le\ 2\exp\Big(-\frac{\tau^2}{16\,T\,M^2}\Big).
--   $$
--
--   This is Hoeffding's inequality for the stream of all covariate–reward pairs, the all-rounds counterpart of `random_sample_concentration` (which sums over the random samples of $k$ only). Applied to the entries $\mathbf 1\{x\in U_k\}f''(r\mid x^\top\xi)x_ix_l$ of the restricted Hessian on a net of the $\ell_1$-ball, it shows that the empirical restricted Hessian over all rounds concentrates around $\mathcal P_x(U_k)\,\mathbb E[\nabla^2\mathcal L(\xi)]$, as in Lemma EC.9. Combined with `whole_curvature_transfer`, this yields the restricted curvature of the whole-sample estimator used in Proposition 6 and Theorem 1. Note that the potential reward $R_s(k)$ enters for every round, observed or not; the statement concerns the primitives, not the data collected by the policy.
--
--   **Formalization Note** The constant comes from the one-sided bound `sparse_chernoff` with $p_i=1$, $m=T$ and $B=2M$ (the centred summands are bounded by $2M$), applied to the sum and to its negation.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec27–ec29, proof of Lemma EC.9, (EC.120)–(EC.123) (Hoeffding bounds); p. ec14, (EC.63); Lemma EC.4 (p. ec11)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Concentration over all rounds** (the Hoeffding steps (EC.63), (EC.120)–(EC.123), applied to the
full i.i.d. stream of covariate–reward pairs). For a bounded measurable `φ` with `|φ| ≤ M` and
`0 < τ ≤ 4TM`, the centred sum of `φ(X_s, R_s(k))` over `s = 1, …, T` exceeds `τ` in absolute value
with probability at most `2 exp(−τ²/(16 T M²))`. -/
theorem whole_sample_concentration {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (k : Fin K) (φ : (Fin d → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (M : ℝ)
    (hM0 : 0 < M) (hM : ∀ p, |φ p| ≤ M) (T : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * T * M) :
    P.real {ω | τ ≤ |∑ s ∈ Finset.Icc 1 T,
        (φ (X s ω, R s ω k) - ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * T * M ^ 2))) := by sorry

end GMCPBandit.Regret
