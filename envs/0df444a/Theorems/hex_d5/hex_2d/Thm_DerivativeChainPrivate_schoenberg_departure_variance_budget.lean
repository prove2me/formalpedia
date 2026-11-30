-- Prove2me | Theorems.hex_d5.hex_2d.Thm_DerivativeChainPrivate_schoenberg_departure_variance_budget
-- name    : DerivativeChainPrivate.schoenberg_departure_variance_budget
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-28T16:49:43.814043+00:00
-- url     : https://prove2.me/theorems/d52de44c-c7cb-5f9c-8d00-3cb6a48cbb81
-- title:
--   Universal Departure-from-Normality Variance Budget and $W_2^2$ Kinetic-Energy Law
-- statement:
--   Let $n \ge 2$, and let $V, W : \mathbb{N} \to \mathbb{R}$ be sequences with $V(1) = 0$ and $V(m) \ge 0$ for $1 \le m \le n$ satisfying Schoenberg's variance monotonicity
--
--   $$
--   (m - 1)V(m - 1) \;\le\; (m - 2)V(m) \qquad (2 \le m \le n).
--   $$
--
--   Define the squared departure from normality $D(m) := (m - 2)V(m) - (m - 1)V(m - 1) \ge 0$. If $W(m)$ satisfies the Hoffman--Wielandt / parallel-axis one-step bound
--
--   $$
--   W(m) \;\le\; \frac{1}{m}\Bigl(\sqrt{2V(m)} + \sqrt{D(m)}\Bigr)^2 + \frac{V(m - 1)}{m} \qquad (2 \le m \le n),
--   $$
--
--   then
--
--   $$
--   \sum_{m=2}^n W(m) \;\le\; (2 + \sqrt{3})\,V(n).
--   $$
--
--   This theorem is the quantitative core of the Universal $W_2$ Kinetic-Energy Law $\sum_{m=2}^n W_2(\mu_m, \mu_{m-1})^2 \le (2 + \sqrt{3})\operatorname{Var}(\mu_n)$ for all complex degree-$n$ polynomials.
-- source:
--   Derivative-Chain Research Delivery (2026-11-20), q1_general_w2_law_and_katom_obstructions.md, Section 1, Theorem 1 (Steps 3--4).

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.schoenberg_departure_variance_budget (n : ℕ) (hn : 2 ≤ n)
    (V W : ℕ → ℝ)
    (hV1 : V 1 = 0)
    (hV_nonneg : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ V m)
    (hmono : ∀ m, 2 ≤ m → m ≤ n →
      ((m : ℝ) - 1) * V (m - 1) ≤ ((m : ℝ) - 2) * V m)
    (hW : ∀ m, 2 ≤ m → m ≤ n →
      W m ≤ (1 / (m : ℝ)) *
        (Real.sqrt (2 * V m) + Real.sqrt (((m : ℝ) - 2) * V m - ((m : ℝ) - 1) * V (m - 1))) ^ 2 +
        V (m - 1) / (m : ℝ)) :
    ∑ m ∈ Finset.Icc 2 n, W m ≤ (2 + Real.sqrt 3) * V n := by sorry
