-- Prove2me | Theorems.hex_6a.hex_3e.Thm_Chemotaxis_Paper1_exists_approx_positive_max_deriv_data_away_C1splice
-- name    : Chemotaxis.Paper1.exists_approx_positive_max_deriv_data_away_C1splice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:35.559778+00:00
-- url     : https://prove2.me/theorems/6a3eb287-55f2-56c3-9bf6-637ae50bf618
-- title:
--   Positive approximate maximum data away from a differentiable exceptional point
-- statement:
--   Let $f$ be a continuous real-valued function on $\mathbb R$, and let $A,\eta,x_1,X\in\mathbb R$. Assume $|f(x)|\le A$ for every $x\in\mathbb R$, $f(x_1)>0$, and $\eta>0$. Assume $f$ is differentiable at the exceptional point $X$ and is twice continuously differentiable at every point other than $X$. Then there is a single point $x_0\in\mathbb R$ with all three properties below, where $f'$ and $f''$ denote the first and second derivatives.
--
--   1. The point $x_0$ is distinct from $X$ and its function value exceeds half the positive reference value at $x_1$.
--   2. The absolute first derivative is strictly below the tolerance $\eta$.
--   3. The second derivative is strictly below $\eta$, without an absolute value.
--   $$
--   \exists x_0\in\mathbb R\quad x_0\ne X,\qquad f(x_0)>\frac{f(x_1)}{2},\qquad |f'(x_0)|<\eta,\qquad f''(x_0)<\eta.
--   $$
--
--   The result provides a positive evaluation point outside the exceptional location at which both derivative bounds hold simultaneously.
-- source:
--   Chemotaxis/Paper1/WavePositivePlateauComparison.lean, lines 195-398, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set Real

theorem Chemotaxis.Paper1.exists_approx_positive_max_deriv_data_away_C1splice
    {f : ℝ → ℝ} {A eta x₁ X : ℝ}
    (hf : Continuous f) (hA : ∀ x, |f x| ≤ A)
    (hpos : 0 < f x₁) (heta : 0 < eta)
    (hXdiff : DifferentiableAt ℝ f X)
    (hf2 : ∀ x, x ≠ X → ContDiffAt ℝ 2 f x) :
    ∃ x₀, x₀ ≠ X ∧
      f x₁ / 2 < f x₀ ∧
      |deriv f x₀| < eta ∧
      deriv (deriv f) x₀ < eta := by sorry
