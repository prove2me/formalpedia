-- Prove2me | Theorems.hex_7e.hex_1e.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bisection
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_bisection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:49.007236+00:00
-- url     : https://prove2.me/theorems/7e1e9623-467e-5553-b86e-b3cd95d9f718
-- title:
--   Bisection bracket for the likelihood-model worst case
-- statement:
--   Bisection bracket for the worst-case distribution in the likelihood uncertainty model.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$. For $\mu>\max_jv_j$ put
--   $$
--   S(\mu)=\sum_k\frac{q_k}{\mu-v_k},\qquad p^\mu_j=\frac{1}{S(\mu)}\cdot\frac{q_j}{\mu-v_j},\qquad G(\mu)=\sum_jq_j\ln\frac{q_j}{p^\mu_j},
--   $$
--   so that $p^\mu$ is a probability vector with positive entries and $G(\mu)$ is its likelihood divergence from $q$. Let $\mu_1\le\mu_2$ with $v_j<\mu_1$ for all $j$, and let $\rho$ satisfy $G(\mu_2)\le\rho\le G(\mu_1)$. Then there is $\mu\in[\mu_1,\mu_2]$ such that
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ p>0,\ \sum_jq_j\ln\frac{q_j}{p_j}\le\rho\Big\}=\mu-\frac{1}{S(\mu)} .
--   $$
--
--   For the likelihood model of Section 13.2(c), the inner maximization of the robust Bellman recursion (13.3.1) is thus solved by a one-dimensional search over $\mu$. Any bracket $[\mu_1,\mu_2]$ on which $G-\rho$ changes sign contains a parameter whose distribution $p^\mu$ is the worst case, which justifies a bisection algorithm.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model', pp. 347-348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_bisection {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (μ₁ μ₂ ρ : ℝ) (hμ : ∀ j, v j < μ₁) (h12 : μ₁ ≤ μ₂)
    (hlo : ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₂ - v k)) * q j / (μ₂ - v j))) ≤ ρ)
    (hhi : ρ ≤ ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ₁ - v k)) * q j / (μ₁ - v j)))) :
    ∃ μ ∈ Set.Icc μ₁ μ₂,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ - 1 / ∑ k, q k / (μ - v k)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
