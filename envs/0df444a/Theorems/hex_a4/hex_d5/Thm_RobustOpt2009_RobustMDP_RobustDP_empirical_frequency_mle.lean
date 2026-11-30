-- Prove2me | Theorems.hex_a4.hex_d5.Thm_RobustOpt2009_RobustMDP_RobustDP_empirical_frequency_mle
-- name    : RobustOpt2009.RobustMDP.RobustDP.empirical_frequency_mle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:56.88178+00:00
-- url     : https://prove2.me/theorems/a4d56c44-4bbf-5e75-8bf9-47237636e087
-- title:
--   Empirical transition frequencies are maximum-likelihood estimates
-- statement:
--   Empirical transition frequencies are maximum-likelihood estimates of a transition distribution.
--
--   Suppose a controlled experiment starting from a fixed state, at a fixed time and under a fixed control action, records $c_j\in\mathbb N$ transitions to state $j$, $j=1,\dots,n$, with total number of recorded transitions $T=\sum_jc_j>0$. Let
--   $$
--   q_j=\frac{c_j}{T}
--   $$
--   be the empirical transition frequencies. Then:
--
--   1. $q\in\Delta_n$, that is, $q$ is a probability distribution;
--   2. $q$ maximizes the log-likelihood of the observed counts: for every $p\in\Delta_n$ with $p_j>0$ whenever $c_j>0$,
--   $$
--   \sum_jc_j\ln p_j\ \le\ \sum_jc_j\ln q_j .
--   $$
--
--   This is the statement in Example 13.2.1 that justifies the likelihood uncertainty model (13.2.1): the reference distribution $q$ is the maximum-likelihood estimate built from observed transition counts, and the likelihood set $\{p:\sum_jq_j\ln(q_j/p_j)\le\rho\}$ collects the distributions whose normalized log-likelihood is within $\rho$ of the maximum.
--
--   **Formalization Note** Terms with $c_j=0$ contribute $0$ to both sides, regardless of $p_j$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Example 13.2.1 'Building uncertainty models' (empirical transition frequencies are the maximum-likelihood estimates), p. 348; likelihood model (13.2.1), p. 347. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem empirical_frequency_mle {n : ℕ} (c : Fin n → ℕ) (hT : 0 < ∑ j, c j) :
    let T : ℝ := ∑ j, (c j : ℝ)
    let q : Fin n → ℝ := fun j => (c j : ℝ) / T
    q ∈ stdSimplex ℝ (Fin n) ∧
    ∀ p ∈ stdSimplex ℝ (Fin n), (∀ j, 0 < c j → 0 < p j) →
      ∑ j, (c j : ℝ) * Real.log (p j) ≤ ∑ j, (c j : ℝ) * Real.log (q j) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
