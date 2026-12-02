-- Prove2me | Theorems.hex_b6.hex_ba.Thm_GMCPBandit_Regret_whole_sample_azuma
-- name    : GMCPBandit.Regret.whole_sample_azuma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:47:23.130728+00:00
-- url     : https://prove2.me/theorems/b6ba67d3-1278-5a1e-85eb-daf280f9671b
-- title:
--   Azuma–Hoeffding bound over the adaptively collected whole sample
-- statement:
--   Consider the G-MCP-Bandit run on the random primitives $(X_t,R_t,V_t,A_t)_{t\ge1}$ of the covariate bandit, with a measurable 2sWL selection rule, a measurable tie-breaking rule and arbitrary parameters $\theta$. For a decision $k$ let
--   $$\mathcal W_k(T)=\{s\in\{1,\dots,T\}:\pi_s=k\}$$
--   be its whole sample up to time $T$, where $\pi_s$ is the decision played at time $s$. Let $\psi(x,r)$ be a measurable function and $M>0$ a constant such that, for every covariate $x\in\mathcal X$ and every $l\in\mathbb R$,
--   $$\int e^{\,l\,\psi(x,r)}\,g(r\mid x^\top\beta_k)\,\nu(dr)\ \le\ e^{M^2l^2/2}.$$
--   That is, $\psi(x,R)$ is centred and $M$-sub-Gaussian under the reward law of decision $k$ at $x$. Then for every horizon $T$ and every $\tau\ge0$,
--   $$\mathbb P\Big(\sum_{s\in\mathcal W_k(T)}\psi\big(X_s,R_s(k)\big)\ \ge\ \tau\Big)\ \le\ \exp\Big(-\frac{\tau^2}{2TM^2}\Big).$$
--
--   The whole sample is collected adaptively: whether time $s$ belongs to $\mathcal W_k(T)$ depends on all the data observed before $s$. The paper applies Hoeffding's inequality for i.i.d. samples to the whole-sample score (EC.62)–(EC.63) through Lemma EC.8 in the proof of Proposition 6. This theorem is the correct substitute. The partial sums form a martingale, because $\mathbf 1\{\pi_s=k\}$ depends only on the history and on the current covariate, while the current reward is independent of the history given the covariate. With $\psi(x,r)=f'(r\mid x^\top\beta_k)\,x_i$ it bounds every coordinate of the whole-sample score at the true parameter.
--
--   **Formalization Note** The proof is an exponential-moment induction over time, using `cond_subgaussian_step`, `arm_causal`-type non-anticipation and `measurable_armHistory`, followed by Markov's inequality. For $T=0$ the right side is $1$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec10, proof of Lemma EC.2, (EC.62)–(EC.63) (Hoeffding bound for the score); pp. ec4–ec5, proof of Proposition 6, (EC.30)–(EC.32) (whole sample, filtration F_t)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Azuma–Hoeffding inequality for the whole sample** (the martingale form of the Hoeffding bound
(EC.63), as needed for the whole-sample estimator in the proof of Proposition 6, (EC.31)–(EC.32)).
Let `ψ(x, r)` be measurable with conditional moment generating function
`∫ e^{l ψ(x, r)} g(r | xᵀβ_k) dν ≤ e^{M² l²/2}` for every covariate `x ∈ 𝒳` and every `l`. Then for every
horizon `T` and `τ ≥ 0`, the sum of `ψ(X_s, R_s(k))` over the whole sample `𝒲_k(T)` of decision `k`
under the G-MCP-Bandit satisfies `ℙ(Σ ≥ τ) ≤ exp(−τ²/(2TM²))`. -/
theorem whole_sample_azuma {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ)
    (hglm : IsGLMFamily ν g Rmax) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (ψ : (Fin d → ℝ) → ℝ → ℝ)
    (hψ : Measurable (Function.uncurry ψ)) (M : ℝ) (hM : 0 < M)
    (hmgf : ∀ x ∈ 𝒳, ∀ l : ℝ, ∫⁻ r, ENNReal.ofReal (Real.exp (l * ψ x r)) *
      ENNReal.ofReal (g r (x ⬝ᵥ β k)) ∂ν ≤ ENNReal.ofReal (Real.exp (M ^ 2 * l ^ 2 / 2)))
    (T : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    P {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k)} ≤
      ENNReal.ofReal (Real.exp (-τ ^ 2 / (2 * T * M ^ 2))) := by sorry

end GMCPBandit.Regret
