-- Prove2me | Theorems.hex_d5.hex_64.Thm_StationaryBipMatching_cmp_test_function
-- name    : StationaryBipMatching.cmp_test_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:36.2887+00:00
-- url     : https://prove2.me/theorems/d564d73d-78e4-5b5c-8037-789b56a77803
-- title:
--   Test function for the comparison chain of Balanced Greedy
-- statement:
--   There are universal constants $\zeta_0 > 0$ and $\delta > 0$ with the following property. Take rates $\lambda_i, \mu_i, \gamma_j > 0$, weights $w_j \ge 0$, a set $E$ of edges, and $0 < \varepsilon' < \delta$. Take nonnegative $x_{i,j}$ and $x_{i,a}$ satisfying:
--   1. $x_{i,a} + \sum_{j : (i,j) \in E} x_{i,j} \le \lambda_i$;
--   2. $\sum_{i \in H,\, (i,j) \in E} x_{i,j} \le \gamma_j\big(1 - e^{-\sum_{i\in H} \lambda_i/\mu_i}\big)$ for every $j$ and every $H$;
--   3. $(1-\varepsilon')\, x_{i,a}/\mu_i \le x_{i,j}/\gamma_j \le x_{i,a}/\mu_i$ for $(i,j) \in E$;
--   4. $\sum_{i : (i,j) \in E} x_{i,j}/\gamma_j \ge 1 - 2\varepsilon'$ whenever $j$ has a kept edge or $w_j > 0$.
--
--   Then for every $\eta > 0$ there is a number $n$ of $\mathrm{BOT}$ sub-queues and a bounded monotone function $W$ on the comparison-chain states such that, for every state $y$,
--   $$\Big(1 - \frac1e + \zeta_0\Big)\sum_j w_j - \eta - \sum_j w_j\,\mathbf 1[\text{some kept neighbour queue of } j \text{ is non-empty in } y] \le (\mathcal G W)(y).$$
--
--   This says that the comparison chain makes every weighted type available with long-run frequency strictly above $1 - 1/e$. It is the quantitative heart of the analysis of Balanced Greedy.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Section 3.2: Claim 3.10, Lemmas 3.11-3.14, Claim 3.17 (pp. 13-20); robust variant with the flow inequality

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Robust Lemma 3.11 for the comparison chain, in test-function form. -/
theorem cmp_test_function : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ) (E : Fin m → Fin k → Prop)
      (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ),
      (∀ i, 0 < lam i) → (∀ i, 0 < mu i) → (∀ j, 0 < gam j) → (∀ j, 0 ≤ w j) →
      0 < ε' → ε' < δ →
      (∀ i j, 0 ≤ x i j) → (∀ i, 0 ≤ xa i) →
      (∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i) →
      (∀ j (H : Finset (Fin m)), ∑ i ∈ H.filter (fun i => E i j), x i j ≤
        gam j * (1 - Real.exp (-(∑ i ∈ H, lam i / mu i)))) →
      (∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i) →
      (∀ j, ((∃ i, E i j) ∨ 0 < w j) →
        1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j) →
      ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (W : CmpState m n → ℝ) (C : ℝ), Monotone W ∧
        (∀ y, |W y| ≤ C) ∧ ∀ y, (1 - 1 / Real.exp 1 + ζ₀) * ∑ j, w j - η - cmpAvail w E y ≤
          cmpGen lam mu gam E n W y := by sorry

end StationaryBipMatching
