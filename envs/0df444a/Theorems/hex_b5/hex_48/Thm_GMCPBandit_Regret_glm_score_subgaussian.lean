-- Prove2me | Theorems.hex_b5.hex_48.Thm_GMCPBandit_Regret_glm_score_subgaussian
-- name    : GMCPBandit.Regret.glm_score_subgaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:25:41.657814+00:00
-- url     : https://prove2.me/theorems/b5483b97-926e-590b-873a-40d909771f6b
-- title:
--   The GLM score is $\sigma$-sub-Gaussian (EC.63)
-- statement:
--   Let $(\nu,g)$ be a GLM reward family: rewards lie in $[-R_{\max},R_{\max}]$ and, at linear predictor $\eta$, the reward $r$ has law $g(r\mid\eta)\,\nu(dr)$. Write $f(r\mid\eta)=-\log g(r\mid\eta)$ and $f'$ for its derivative in $\eta$. Assume that for every $r\in[-R_{\max},R_{\max}]$ the map $\eta\mapsto f(r\mid\eta)$ is smooth and
--   $$|f'(r\mid\eta)|\le\sigma\qquad\text{for all }|\eta|\le B,$$
--   with $B>0$. Then for every $|\eta|\le B$ and all real $c,t$,
--   $$\int e^{\,t\,c\,f'(r\mid\eta)}\,g(r\mid\eta)\,\nu(dr)\ \le\ \exp\Big(\frac{(c\sigma)^2t^2}{2}\Big),$$
--   and the integrand is $\nu$-integrable.
--
--   That is, the score $f'(r\mid\eta)$ of a single observation, scaled by any constant $c$ (in the paper, a covariate entry $x_{j,i}$), is $|c|\sigma$-sub-Gaussian under the reward law. This is the property invoked just before (EC.63) to apply Hoeffding's inequality to the score of the empirical loss. It is the one-step bound from which exponential concentration of the score follows, including for adaptively collected samples, where the score sum is a martingale.
--
--   **Formalization Note** The proof combines the score identity $\int f'(r\mid\eta)g(r\mid\eta)\,d\nu=0$ (`glm_score_mean_zero`) with Hoeffding's lemma under the probability measure $g(\cdot\mid\eta)\,\nu$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec10, proof of Lemma EC.2, the sentence before (EC.63) ("f'(r_j|x_j^T β^true) is a σ-subgaussian random variable"); assumption A.5, p. 9

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Sub-Gaussian score** (the claim before (EC.63), p. ec10: `f'(r_j | x_jᵀβ^true)` is
σ-subgaussian). For a GLM reward family whose negative log-density `η ↦ f(r | η)` is smooth with
`|f'(r | η)| ≤ σ` for `|η| ≤ B` (`B > 0`), for every `|η| ≤ B` and all `c, t`, under the reward law
`g(· | η) ν` the variable `c f'(r | η)` has moment generating function at most
`exp((cσ)² t²/2)` (and the integrand is integrable). -/
theorem glm_score_subgaussian (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ) (hB : 0 < B)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (η : ℝ) (hη : |η| ≤ B) (c t : ℝ) :
    Integrable (fun r => Real.exp (t * (c * deriv (fun η => negLogDens g r η) η)) * g r η) ν ∧
    ∫ r, Real.exp (t * (c * deriv (fun η => negLogDens g r η) η)) * g r η ∂ν ≤
      Real.exp ((c * σ) ^ 2 * t ^ 2 / 2) := by sorry

end GMCPBandit.Regret
