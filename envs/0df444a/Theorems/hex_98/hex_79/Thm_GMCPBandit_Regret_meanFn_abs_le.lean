-- Prove2me | Theorems.hex_98.hex_79.Thm_GMCPBandit_Regret_meanFn_abs_le
-- name    : GMCPBandit.Regret.meanFn_abs_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:08:50.719952+00:00
-- url     : https://prove2.me/theorems/9879e643-6fbd-502a-8e57-7b1dd1e24778
-- title:
--   Expected rewards are bounded: $|\mu(\eta)|\le R_{\max}$
-- statement:
--   Let $(\nu,g)$ be a generalized linear reward family as in §3: $\nu$ is concentrated on $[-R_{\max},R_{\max}]$, and for every linear predictor $\eta$ the density $g(\cdot\mid\eta)$ is positive on $[-R_{\max},R_{\max}]$, $\nu$-integrable and normalized. Then the mean reward
--   $$\mu(\eta)=\int r\,g(r\mid\eta)\,d\nu(r)$$
--   satisfies $|\mu(\eta)|\le R_{\max}$ for every $\eta\in\mathbb R$.
--
--   This is the bound $|R_k|\le R_{\max}$ of A.1 passed to expectations. In the proof of Theorem 1 it bounds the regret of a single round by $\max_k\mu(x^\top\beta_k)-\mu(x^\top\beta_{\pi_t})\le2R_{\max}$. This is used for the exploration rounds (EC.34) and for the rounds in which the estimates are inaccurate ((EC.40), (EC.42)).
--
--   **Formalization Note** The hypothesis is `IsGLMFamily ν g Rmax`; $\mu$ is `meanFn ν g`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. 6–8 (model, A.1: |R_k| ≤ R_max); used in the proof of Theorem 1, pp. ec5–ec7, (EC.34), (EC.40), (EC.42)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Bounded expected reward.** For a GLM reward family concentrated on `[−R_max, R_max]`, the
mean reward `μ(η) = ∫ r g(r | η) dν(r)` satisfies `|μ(η)| ≤ R_max` for every linear predictor `η`.
Hence the per-round regret `max_k μ(xᵀβ_k) − μ(xᵀβ_{π})` lies in `[0, 2R_max]`. -/
theorem meanFn_abs_le (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (η : ℝ) : |meanFn ν g η| ≤ Rmax := by sorry

end GMCPBandit.Regret
