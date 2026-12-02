-- Prove2me | Theorems.hex_81.hex_83.Thm_GMCPBandit_Regret_cond_subgaussian_step
-- name    : GMCPBandit.Regret.cond_subgaussian_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:29:57.489908+00:00
-- url     : https://prove2.me/theorems/8183d797-7a25-5962-b212-84ecb122704c
-- title:
--   One-step conditional sub-Gaussian bound for an adaptively selected score
-- statement:
--   Let $(\Omega,\mathbb P)$ be a probability space and $(\nu,g)$ a GLM reward family. Consider:
--
--   1. a **history** $H$, a random element of a measurable space $\mathcal B$;
--   2. a **current observation** $(X,R)$, with $X\in\mathcal X$ (a measurable set of covariates) and $R\in\mathbb R$, such that $H$ is independent of $(X,R)$ and
--   $$\mathbb P(X\in S,\ R\in B)=\int_S\int_B g(r\mid x^\top\beta_k)\,\nu(dr)\,\mathcal P_x(dx)$$
--   for all measurable $S,B$, that is, $X\sim\mathcal P_x$ and, given $X=x$, $R$ has law $g(\cdot\mid x^\top\beta_k)\,\nu$;
--   3. a **selection event** $E\subseteq\mathcal B\times\mathbb R^d$, measurable, so that the indicator $\mathbf 1_E(H,X)$ depends only on the history and the current covariate;
--   4. a measurable $\psi(x,r)$ and a constant $c\ge0$ with
--   $$\int e^{\psi(x,r)}\,g(r\mid x^\top\beta_k)\,\nu(dr)\le e^{c}\qquad\text{for every }x\in\mathcal X.$$
--
--   Then for every measurable $\varphi:\mathcal B\to\mathbb R$,
--   $$\mathbb E\Big[\exp\big(\varphi(H)+\mathbf 1_E(H,X)\,\psi(X,R)\big)\Big]\ \le\ e^{c}\ \mathbb E\big[\exp\varphi(H)\big].$$
--
--   In the G-MCP-Bandit, $H$ collects the past covariates, rewards and coins together with the current coins, $\mathbf 1_E(H,X_t)=\mathbf 1\{\pi_t=k\}$ is the decision to play arm $k$ at time $t$, and $\psi$ is a multiple of the score $f'(R_t(k)\mid X_t^\top\beta_k)X_{t,i}$. The whole sample of arm $k$ is collected adaptively, so its score is a martingale rather than a sum of independent terms. This lemma is the induction step of the exponential-moment (Azuma–Hoeffding) bound that replaces the i.i.d. Hoeffding inequality (EC.63) when bounding the whole-sample score in the proof of Proposition 6.
--
--   **Formalization Note** The expectations are lower Lebesgue integrals of $\mathrm{ENNReal.ofReal}\circ\exp$, so no integrability hypotheses are needed. The hypothesis on $\psi$ is supplied by `glm_score_subgaussian`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec4–ec5, proof of Proposition 6, (EC.31)–(EC.32), which applies Lemma EC.8 to the whole sample; p. ec10, proof of Lemma EC.2, (EC.62)–(EC.63) (Hoeffding bound for the score)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **One step of the score martingale** (used for the whole-sample score in the proof of
Proposition 6, (EC.32), via (EC.62)–(EC.63)). Let the history `H` be independent of the current
observation `(X, R_k)`, whose law is `𝒫_x(dx) g(r | xᵀβ_k) ν(dr)` with `X ∈ 𝒳`. Let the selection
indicator `1_E(H, X)` depend on the history and the current covariate only, and let
`∫ e^{ψ(x, r)} g(r | xᵀβ_k) dν ≤ e^c` for every `x ∈ 𝒳`, with `c ≥ 0`. Then for every measurable
`φ`, `𝔼[exp(φ(H) + 1_E(H, X) ψ(X, R_k))] ≤ e^c 𝔼[exp φ(H)]`. -/
theorem cond_subgaussian_step {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (βk : Fin d → ℝ) (H : Ω → β) (X : Ω → Fin d → ℝ) (Rk : Ω → ℝ)
    (hH : Measurable H) (hX : Measurable X) (hR : Measurable Rk)
    (hind : IndepFun H (fun ω => (X ω, Rk ω)) P)
    (hlaw : ∀ S : Set (Fin d → ℝ), ∀ B : Set ℝ, MeasurableSet S → MeasurableSet B →
      P {ω | X ω ∈ S ∧ Rk ω ∈ B} = ∫⁻ x in S, ∫⁻ r in B, ENNReal.ofReal (g r (x ⬝ᵥ βk)) ∂ν ∂PX)
    (h𝒳 : MeasurableSet 𝒳) (hX𝒳 : ∀ ω, X ω ∈ 𝒳)
    (φ : β → ℝ) (hφ : Measurable φ) (E : Set (β × (Fin d → ℝ))) (hE : MeasurableSet E)
    (ψ : (Fin d → ℝ) → ℝ → ℝ) (hψ : Measurable (Function.uncurry ψ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x ∈ 𝒳, ∫⁻ r, ENNReal.ofReal (Real.exp (ψ x r)) * ENNReal.ofReal (g r (x ⬝ᵥ βk)) ∂ν ≤
      ENNReal.ofReal (Real.exp c)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω) +
        E.indicator (fun _ => (1 : ℝ)) (H ω, X ω) * ψ (X ω) (Rk ω))) ∂P ≤
      ENNReal.ofReal (Real.exp c) * ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω))) ∂P := by sorry

end GMCPBandit.Regret
