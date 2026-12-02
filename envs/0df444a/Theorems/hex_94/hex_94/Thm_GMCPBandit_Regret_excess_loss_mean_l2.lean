-- Prove2me | Theorems.hex_94.hex_94.Thm_GMCPBandit_Regret_excess_loss_mean_l2
-- name    : GMCPBandit.Regret.excess_loss_mean_l2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:34.222758+00:00
-- url     : https://prove2.me/theorems/949440c4-7d8c-5583-89e5-187181a1c7ea
-- title:
--   Population excess loss controls the $L^2(\mathcal P_x)$ error of the expected reward
-- statement:
--   Let $\{g(\cdot\mid\eta)\}$ be the generalized linear reward family of §3, with base measure $\nu$ concentrated on $[-R_{\max},R_{\max}]$, mean $\mu(\eta)=\int r\,g(r\mid\eta)\,d\nu(r)$ and negative log-likelihood $f(r\mid\eta)=-\log g(r\mid\eta)$. Assume:
--
--   1. for $r\in[-R_{\max},R_{\max}]$ the map $\eta\mapsto f(r\mid\eta)$ is differentiable with $|f'(r\mid\eta)|\le\sigma$ for $|\eta|\le B$;
--   2. $\mathcal P_x$ is a finite measure on $\mathbb R^d$ concentrated on a set $\mathcal X$;
--   3. $\beta_0,\beta'\in\mathbb R^d$ satisfy $|x^\top\beta_0|\le B$ and $|x^\top\beta'|\le B$ for all $x\in\mathcal X$.
--
--   Then
--
--   $$
--   \int\big(\mu(x^\top\beta')-\mu(x^\top\beta_0)\big)^2\,d\mathcal P_x(x)\ \le\ 4R_{\max}^2\int\!\!\int\big(f(r\mid x^\top\beta')-f(r\mid x^\top\beta_0)\big)\,g(r\mid x^\top\beta_0)\,d\nu(r)\,d\mathcal P_x(x).
--   $$
--
--   The right side is $4R_{\max}^2$ times the excess population loss $\mathcal L(\beta')-\mathcal L(\beta_0)$, where $\mathcal L(\xi)=\mathbb E[f(R\mid X^\top\xi)]$ and the data are generated with parameter $\beta_0$. The lemma turns a bound on the excess loss of an estimate, which is what empirical-risk arguments deliver, into a bound on the average squared error of the predicted expected reward $\mu(x^\top\beta')$ over the covariate distribution. In the analysis of the G-MCP-Bandit it applies to the random-sample estimate $\beta^{\rm random}_k$ of every decision $k$, including the suboptimal decisions of $\mathcal K_s$, for which no restricted-eigenvalue condition is available.
--
--   **Formalization Note** The left side is a lower Lebesgue integral, so no measurability of $x\mapsto\mu(x^\top\beta')$ is needed. The inner integral on the right is measurable in $x$ because $\nu$ is s-finite (it has a positive density with respect to a finite measure), and it is bounded on $\mathcal X$ by $2|\sigma||B|$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. 6–7, §3 (GLM family, E[R_k | x, β_k] = μ(xᵀβ_k), loss f = −log g); p. 10, A.5; used for the accuracy of the random-sample estimates in the proof of Theorem 1 (p. 15)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Excess population loss bounds the mean-reward error** (GLM setting of §3 and A.5). If
`|xᵀβ₀|, |xᵀβ'| ≤ B` on `𝒳` and `𝒫_x(𝒳ᶜ) = 0`, then
`∫ (μ(xᵀβ') − μ(xᵀβ₀))² d𝒫_x ≤ 4R_max² · 𝔼_{x, r ∼ g(·|xᵀβ₀)}[f(r|xᵀβ') − f(r|xᵀβ₀)]`. -/
theorem excess_loss_mean_l2 {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX]
    (𝒳 : Set (Fin d → ℝ)) (hPX : PX 𝒳ᶜ = 0) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (β0 β' : Fin d → ℝ) (hB : ∀ x ∈ 𝒳, |x ⬝ᵥ β0| ≤ B ∧ |x ⬝ᵥ β'| ≤ B) :
    ∫⁻ x, ENNReal.ofReal ((meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)) ^ 2) ∂PX ≤
      ENNReal.ofReal (4 * Rmax ^ 2 * ∫ x, (∫ r, (negLogDens g r (x ⬝ᵥ β') -
        negLogDens g r (x ⬝ᵥ β0)) * g r (x ⬝ᵥ β0) ∂ν) ∂PX) := by sorry

end GMCPBandit.Regret
