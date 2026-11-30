-- Prove2me | Theorems.hex_a3.hex_f7.Thm_RobustOpt2009_RobustMDP_RobustDP_approximate_evaluation
-- name    : RobustOpt2009.RobustMDP.RobustDP.approximate_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:38:52.378431+00:00
-- url     : https://prove2.me/theorems/a3f70628-d55b-5a99-b439-a6aa585121a8
-- title:
--   Approximate worst-case policy evaluation: error at most (N−t)ε
-- statement:
--   An approximate solution of the policy-evaluation recursion (13.3.4) is close to the true worst-case value of the strategy, with an error that accumulates at most linearly in the number of remaining stages.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m$ actions, horizon $N$, terminal cost $c_N$, and stage operators $Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j)$. Fix a control strategy $u=(u_t)_{t<N}$ and let $v^u$ be its worst-case value function, defined by $v^u_t=c_N$ for $t\ge N$ and
--
--   $$
--   v^u_t(i)=Q_t\big(i,u_t(i);v^u_{t+1}\big),\qquad t<N .
--   $$
--
--   Let $w=(w_t)_{t\in\mathbb N}$ be any family of vectors with exact terminal values $w_t=c_N$ for $t\ge N$ that satisfies the recursion up to an error $\varepsilon$ per stage:
--
--   $$
--   \big|w_t(i)-Q_t\big(i,u_t(i);w_{t+1}\big)\big|\le\varepsilon\qquad\text{for all } t<N,\ i .
--   $$
--
--   Then for every stage $t$ and state $i$,
--
--   $$
--   \big|w_t(i)-v^u_t(i)\big|\le (N-t)^+\,\varepsilon .
--   $$
--
--   The evaluation recursion (13.3.4) requires the inner worst-case expectations to be computed exactly; in practice these are solutions of convex programs computed to finite accuracy. This statement guarantees that the computed worst-case cost of a fixed strategy remains reliable, with error at most $\varepsilon$ times the number of remaining stages.
--
--   **Formalization Note** $(N-t)^+$ is the truncated natural-number subtraction `N - t` cast to the reals.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: worst-case evaluation recursion (13.3.4), pp. 349-350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem approximate_evaluation {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (w : ℕ → Fin n → ℝ) (ε : ℝ) (hT : ∀ t, N ≤ t → w t = M.terminal)
    (hrec : ∀ (t : ℕ) (h : t < N) (i : Fin n),
      |w t i - Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))| ≤ ε) :
    ∀ (t : ℕ) (i : Fin n), |w t i - Robust.policyValue M u t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
