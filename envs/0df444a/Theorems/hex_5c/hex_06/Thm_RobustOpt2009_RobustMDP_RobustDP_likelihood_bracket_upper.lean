-- Prove2me | Theorems.hex_5c.hex_06.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_bracket_upper
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_bracket_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:19:58.776693+00:00
-- url     : https://prove2.me/theorems/5c06d005-95e4-5347-9129-dbb12534c51d
-- title:
--   Explicit right end of the likelihood bisection bracket
-- statement:
--   Explicit upper bound on the likelihood divergence of the candidate worst-case distributions.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ satisfy $a\le v_j\le b$ for all $j$. For $\mu>b$ put
--   $$
--   S(\mu)=\sum_k\frac{q_k}{\mu-v_k},\qquad p^\mu_j=\frac{q_j}{S(\mu)\,(\mu-v_j)} .
--   $$
--   Then
--   $$
--   G(\mu)=\sum_jq_j\ln\frac{q_j}{p^\mu_j}\ \le\ \ln\frac{\mu-a}{\mu-b}.
--   $$
--
--   The bound gives an explicit right end of the bisection bracket used to compute the worst case in the likelihood model (Section 13.2(c)) inside the robust recursion (13.3.1). For $\rho>0$, choosing $\mu_2=b+(b-a)/(e^\rho-1)$ makes the right-hand side equal to $\rho$, so $G(\mu_2)\le\rho$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model', pp. 347-348; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_bracket_upper {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (a b μ : ℝ) (ha : ∀ j, a ≤ v j) (hb : ∀ j, v j ≤ b)
    (hμ : b < μ) :
    ∑ j, q j * Real.log (q j / ((1 / ∑ k, q k / (μ - v k)) * q j / (μ - v j))) ≤
      Real.log ((μ - a) / (μ - b)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
