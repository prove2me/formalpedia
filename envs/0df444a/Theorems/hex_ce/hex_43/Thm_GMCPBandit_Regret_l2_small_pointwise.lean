-- Prove2me | Theorems.hex_ce.hex_43.Thm_GMCPBandit_Regret_l2_small_pointwise
-- name    : GMCPBandit.Regret.l2_small_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:12:45.710217+00:00
-- url     : https://prove2.me/theorems/ce4331d1-ec3a-55d4-8ee3-5ff9fee9995b
-- title:
--   Small $L^2(\mathcal P_x)$ error of a uniformly continuous function forces small error $\mathcal P_x$-almost everywhere
-- statement:
--   Let $\mathcal P_x$ be a finite measure on $\mathbb R^d$ (with the sup-norm distance) concentrated on the box $\{x:\|x\|_\infty\le x_{\max}\}$, and let $r>0$. Then there is a constant $p>0$, depending only on $\mathcal P_x$, $x_{\max}$ and $r$, with the following property. Let $\delta>0$, and let $\varphi:\mathbb R^d\to\mathbb R$ satisfy $|\varphi(x)-\varphi(y)|\le\delta/2$ whenever $\|x-y\|_\infty<r$. If
--
--   $$
--   \int\varphi(x)^2\,d\mathcal P_x(x)\ <\ \Big(\frac\delta2\Big)^2p,
--   $$
--
--   then $|\varphi(x)|\le\delta$ for $\mathcal P_x$-almost every $x$.
--
--   In the regret analysis of the G-MCP-Bandit (proof of Theorem 1, p. 15 and §EC.3), the first level of the bi-level policy needs the random-sample estimates $\widehat\beta_k$ to predict the expected reward to accuracy $h/4$ at the arriving covariate $x_t$, for every arm. Loss-based arguments only control an averaged error $\int(\mu(x^\top\widehat\beta_k)-\mu(x^\top\beta_k))^2\,d\mathcal P_x$. The function $\varphi(x)=\mu(x^\top\widehat\beta_k)-\mu(x^\top\beta_k)$ is Lipschitz in $x$ with a constant depending only on $b$ and the bounds of A.5, uniformly over the $\ell_1$-ball $\|\widehat\beta_k\|_1\le b$. The lemma therefore turns the averaged error into accuracy at $\mathcal P_x$-almost every covariate, with a threshold $p$ that does not depend on the estimate.
--
--   **Formalization Note** The integral is a lower Lebesgue integral of $\varphi^2$, so no integrability or measurability assumption on $\varphi$ is needed. The constant $p$ is the smallest positive $\mathcal P_x$-mass among finitely many balls of radius $r/2$ covering the box.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 8, A.1 (bounded covariates ‖x‖∞ ≤ x_max); p. 15, Theorem 1 and its proof (pp. ec5–ec7): accuracy of the random-sample estimates at x_t for the first-level shortlist

import Mathlib

open MeasureTheory Metric

namespace GMCPBandit.Regret

/-- **From integrated to pointwise accuracy** for covariates bounded by `x_max` (A.1, p. 8). For a
finite measure `𝒫_x` on `ℝ^d` concentrated on the box `‖x‖_∞ ≤ x_max` and a radius `r > 0`, there is
`p > 0` such that every function `φ` that oscillates by at most `δ/2` on pairs at distance `< r` and
has `∫ φ² d𝒫_x < (δ/2)² p` satisfies `|φ| ≤ δ` `𝒫_x`-almost everywhere. -/
theorem l2_small_pointwise {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (xmax r : ℝ)
    (hr : 0 < r) (hsupp : PX {x | ¬ ∀ i, |x i| ≤ xmax} = 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ (φ : (Fin d → ℝ) → ℝ) (δ : ℝ), 0 < δ →
      (∀ x y, dist x y < r → |φ x - φ y| ≤ δ / 2) →
      ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX < ENNReal.ofReal ((δ / 2) ^ 2 * p) →
      PX {x | δ < |φ x|} = 0 := by sorry

end GMCPBandit.Regret
