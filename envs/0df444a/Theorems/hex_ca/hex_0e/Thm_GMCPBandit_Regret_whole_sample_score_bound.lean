-- Prove2me | Theorems.hex_ca.hex_0e.Thm_GMCPBandit_Regret_whole_sample_score_bound
-- name    : GMCPBandit.Regret.whole_sample_score_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:53:59.0846+00:00
-- url     : https://prove2.me/theorems/ca0e9e1e-8751-53e7-ae02-4ce119d5e8ab
-- title:
--   Whole-sample score bound: martingale version of (EC.63)
-- statement:
--   Assume A.1 and A.5, and run the G-MCP-Bandit (any parameters, any measurable 2sWL selection rule and tie-breaking rule) on the random primitives of the covariate bandit. For a decision $k$ let $\mathcal W_k(T)=\{s\le T:\pi_s=k\}$ be its whole sample up to time $T$. Write $f(r\mid\eta)=-\log g(r\mid\eta)$ and $f'$ for its derivative in $\eta$. Then for every coordinate $i$, horizon $T$ and $\tau\ge0$,
--   $$\mathbb P\Big(\Big|\sum_{s\in\mathcal W_k(T)}f'\big(R_s(k)\mid X_s^\top\beta_k\big)\,X_{s,i}\Big|\ge\tau\Big)\ \le\ 2\exp\Big(-\frac{\tau^2}{2T\,\sigma^2x_{\max}^2}\Big).$$
--
--   The left side is $n$ times the $i$-th coordinate of the score $\nabla\mathcal L(\beta_k)$ of the whole-sample loss, where $n=|\mathcal W_k(T)|$. This is the bound (EC.63) that the proof of Proposition 6 needs for the whole sample, via Lemma EC.8. The paper obtains (EC.63) from Hoeffding's inequality for i.i.d. samples. The whole sample is selected adaptively, so this theorem instead derives the bound from the martingale structure of the score (`whole_sample_azuma`). Together with a lower bound on $n$ of order $T$, it controls the whole-sample score at the scale $\lambda_2(T)\asymp\sqrt{\log(T+1)/(T+1)}$ with failure probability polynomially small in $T$.
--
--   **Formalization Note** The sub-Gaussian parameter $\sigma x_{\max}$ comes from `glm_score_subgaussian` with $|X_{s,i}|\le x_{\max}$ and $|X_s^\top\beta_k|\le bx_{\max}$ (A.1). For $T=0$ the right side is $2$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec10, proof of Lemma EC.2, (EC.62)–(EC.63); pp. ec4–ec5, proof of Proposition 6, (EC.31)–(EC.32); assumptions A.1, A.5 (pp. 8–9)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Whole-sample score concentration** (the bound (EC.63) for the score of the whole-sample loss at
`β_k`, as used in the proof of Proposition 6 via Lemma EC.8). Under A.1 and A.5, for every decision
`k`, coordinate `i`, horizon `T` and `τ ≥ 0`,
`ℙ(|∑_{s ∈ 𝒲_k(T)} f'(R_s(k) | X_sᵀβ_k) X_{s,i}| ≥ τ) ≤ 2 exp(−τ²/(2T(σx_max)²))`, although the whole
sample `𝒲_k(T)` is selected adaptively by the G-MCP-Bandit. -/
theorem whole_sample_score_bound {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b σ σ2 σ3 : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (i : Fin d) (T : ℕ) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    P {ω | τ ≤ |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i|} ≤
      ENNReal.ofReal (2 * Real.exp (-τ ^ 2 / (2 * T * (σ * xmax) ^ 2))) := by sorry

end GMCPBandit.Regret
