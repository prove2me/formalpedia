-- Prove2me | Theorems.hex_ac.hex_23.Thm_DerivativeChainPrivate_collinear_adaptive_block_transport
-- name    : DerivativeChainPrivate.collinear_adaptive_block_transport
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-29T04:10:32.613467+00:00
-- url     : https://prove2.me/theorems/ac236223-24d9-5231-8404-8e20b0fd6572
-- title:
--   Collinear Adaptive Contiguous-Block Transport Bound ($2\sqrt{3} < 4$)
-- statement:
--   Let $1 \le r \le n$, and let $D, \sigma : \mathbb{N} \to \mathbb{R}$ be nonnegative sequences ($D_1 = 0$) representing pairwise root-distance sums $D_m$ and root standard deviations $\sigma_m$ of a collinear derivative tower. Suppose that for every $2 \le m \le n$:
--
--   1. $D_{m-1} \ge \frac{m - 2}{m + 1} D_m$ (Hermitian compression pairwise-distance comparison),
--   2. $D_m \le m \sqrt{\frac{m^2 - 1}{3}}\,\sigma_m$ (Cauchy--Gini variance bound), and
--   3. $\sigma_{m-1}^2 \le \frac{m - 2}{m - 1}\sigma_m^2$ (Schoenberg variance recurrence).
--
--   Then the exact collinear Wasserstein-1 transport sum over any contiguous block $[r, n]$ satisfies
--
--   $$
--   \sum_{m = r + 1}^n \frac{D_m - D_{m-1}}{m(m - 1)} \;\le\; 2\sqrt{3}\,(\sigma_n - \sigma_r).
--   $$
--
--   This theorem verifies the adaptive block transport inequality with constant $2\sqrt{3} < 4$ on every contiguous block of any collinear-rooted derivative tower without assuming standardized-Gini monotonicity.
-- source:
--   Derivative-Chain Research Continuation (2026-11-25), branch origin/codex/q2-unrestricted-push-20261125, transport-bridges-20261125/RESULT.md Section 4 eqs. (C)--(D).

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.collinear_adaptive_block_transport (r n : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (D σ : ℕ → ℝ)
    (hD1 : D 1 = 0)
    (hD_nn : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ D m)
    (hσ_nn : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ σ m)
    (hcomp : ∀ m, 2 ≤ m → m ≤ n →
      (((m : ℝ) - 2) / ((m : ℝ) + 1)) * D m ≤ D (m - 1))
    (hgini : ∀ m, 2 ≤ m → m ≤ n →
      D m ≤ (m : ℝ) * Real.sqrt (((m : ℝ) ^ 2 - 1) / 3) * σ m)
    (hvar : ∀ m, 2 ≤ m → m ≤ n →
      (σ (m - 1)) ^ 2 ≤ (((m : ℝ) - 2) / ((m : ℝ) - 1)) * (σ m) ^ 2) :
    ∑ m ∈ Finset.Icc (r + 1) n, ((D m - D (m - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) ≤
      2 * Real.sqrt 3 * (σ n - σ r) := by sorry
