-- Prove2me | Theorems.hex_4e.hex_ed.Thm_DerivativeChainPrivate_real_root_w1_tower_bound
-- name    : DerivativeChainPrivate.real_root_w1_tower_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-28T17:02:49.642613+00:00
-- url     : https://prove2.me/theorems/4eedbcf4-8b83-5261-8204-eb4feece7a23
-- title:
--   Exact Real-Root Global Wasserstein-1 Tower Bound $< (\frac{5}{2} + \frac{1}{4}\ln 3)R$
-- statement:
--   Let $n \ge 2$ and $R > 0$. Suppose a sequence of empirical Gini values $G : \mathbb{N} \to \mathbb{R}$ satisfies $G(1) = 0$, $G(n) \le R/2$, and for every $2 \le m \le n - 1$,
--
--   $$
--   G(m) \;\le\; R\,\psi_{\mathrm{Gini}}\!\left(\frac{m - 1}{n - 1}\right),
--   $$
--
--   where $\psi_{\mathrm{Gini}}(v) = \sqrt{v/3}$ for $v \le \frac{1}{3}$ and $\frac{1}{2} - \frac{3}{8}(1 - v)^2$ for $v > \frac{1}{3}$. Then the telescoped Rolle--Gini Wasserstein-1 tower sum satisfies
--
--   $$
--   \sum_{m=2}^n \left(\frac{m}{m - 1} G(m) - \frac{m - 1}{m} G(m - 1)\right) \;<\; \left(\frac{5}{2} + \frac{1}{4}\ln 3\right) R \;\approx\; 2.774653\,R.
--   $$
--
--   Combined with the exact Rolle--Gini identity $W_1(\mu_m, \mu_{m-1}) = \frac{m}{m-1}G(\mu_m) - \frac{m-1}{m}G(\mu_{m-1})$, Schoenberg's variance monotonicity, and Lemma 2.1, this yields a universal real-root total Wasserstein-1 bound strictly below $2.775\,R < 4\,R$ for all degrees $n \ge 2$.
-- source:
--   Derivative-Chain Research Delivery (2026-11-20), direct_q1_q2_synthesis_and_new_theorems.md, Section 3, Theorem 2(2).

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.real_root_w1_tower_bound (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R)
    (G : ℕ → ℝ)
    (hG1 : G 1 = 0)
    (hGn : G n ≤ R / 2)
    (hGm : ∀ m, 2 ≤ m → m ≤ n - 1 →
      let v : ℝ := ((m : ℝ) - 1) / ((n : ℝ) - 1)
      G m ≤ R * (if v ≤ (1 : ℝ) / 3 then Real.sqrt (v / 3)
                 else (1 : ℝ) / 2 - (3 : ℝ) / 8 * (1 - v) ^ 2)) :
    ∑ m ∈ Finset.Icc 2 n,
      (((m : ℝ) / ((m : ℝ) - 1)) * G m - (((m : ℝ) - 1) / (m : ℝ)) * G (m - 1)) <
      ((5 : ℝ) / 2 + (1 : ℝ) / 4 * Real.log 3) * R := by sorry
