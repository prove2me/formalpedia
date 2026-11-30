-- Prove2me | Theorems.hex_c2.hex_8d.Thm_DerivativeChainPrivate_gauss_radau_divided_difference_bound
-- name    : DerivativeChainPrivate.gauss_radau_divided_difference_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-28T16:39:52.214928+00:00
-- url     : https://prove2.me/theorems/c28d36c5-2e54-5751-83bb-c6c0d1cabbdd
-- title:
--   Gauss--Radau Divided-Difference Cauchy--Stieltjes Barrier Bound
-- statement:
--   Let $r_1, \dots, r_n \in (-\infty, B]$ ($n \ge 1$, $B > 0$) be real numbers with empirical mean $\frac{1}{n}\sum_{i=1}^n r_i = 0$ and empirical variance $V = \frac{1}{n}\sum_{i=1}^n r_i^2 \ge 0$. Set $c := V/B \ge 0$. Then for every $x > B$,
--
--   $$
--   \frac{1}{n} \sum_{i=1}^n \frac{1}{x - r_i} \;\le\; \frac{x - B + V/B}{(x - B)(x + V/B)}.
--   $$
--
--   This exact two-moment Cauchy--Stieltjes barrier inequality (attained by the two-point Gauss--Radau measure supported on $\{-V/B, B\}$) is the analytic core of the Variance-Refined Markov--Krein Confinement Theorem for derivative towers.
--
--   **Formalization Note** The mean-zero and variance conditions are stated in cleared-denominator form $\sum_{i : \operatorname{Fin} n} r_i = 0$ and $\sum_{i : \operatorname{Fin} n} r_i^2 = n V$ with $n > 0$, $B > 0$, $V \ge 0$, and $x > B$.
-- source:
--   Derivative-Chain Research Delivery (2026-11-20), direct_q1_q2_synthesis_and_new_theorems.md, Section 2, Theorem 1(1) (Gauss--Radau Divided-Difference Barrier Identity).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.gauss_radau_divided_difference_bound {n : ℕ}
    (r : Fin n → ℝ) (B V x : ℝ)
    (hn : 0 < n) (hB : 0 < B) (hV : 0 ≤ V) (hx : B < x)
    (hmean : ∑ i : Fin n, r i = 0)
    (hvar : ∑ i : Fin n, (r i) ^ 2 = (n : ℝ) * V)
    (hupper : ∀ i, r i ≤ B) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (1 / (x - r i)) ≤
      (x - B + V / B) / ((x - B) * (x + V / B)) := by sorry
