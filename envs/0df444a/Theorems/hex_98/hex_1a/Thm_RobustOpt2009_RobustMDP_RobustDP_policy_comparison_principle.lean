-- Prove2me | Theorems.hex_98.hex_1a.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_comparison_principle
-- name    : RobustOpt2009.RobustMDP.RobustDP.policy_comparison_principle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:07:49.567304+00:00
-- url     : https://prove2.me/theorems/981a5ed2-890e-54e3-b201-39453e403fda
-- title:
--   Comparison principle for worst-case policy evaluation (13.3.4)
-- statement:
--   Comparison principle for the worst-case evaluation of a fixed control strategy: subsolutions of the evaluation recursion (13.3.4) lie below the worst-case value function, and supersolutions lie above it.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m$ actions, horizon $N$, terminal cost $c_N$, and stage operators
--   $$
--   Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j).
--   $$
--   Fix a strategy $u=(u_t)_{t<N}$ and let $v^u$ be its worst-case value function, given by $v^u_t=c_N$ for $t\ge N$ and $v^u_t(i)=Q_t(i,u_t(i);v^u_{t+1})$ for $t<N$. Let $w=(w_t)_{t\in\mathbb N}$ be any family of vectors in $\mathbb R^n$.
--
--   1. If $w_t\le c_N$ for $t\ge N$ and $w_t(i)\le Q_t\big(i,u_t(i);w_{t+1}\big)$ for all $t<N$ and $i$, then $w_t(i)\le v^u_t(i)$ for all $t,i$.
--   2. If $w_t\ge c_N$ for $t\ge N$ and $Q_t\big(i,u_t(i);w_{t+1}\big)\le w_t(i)$ for all $t<N$ and $i$, then $v^u_t(i)\le w_t(i)$ for all $t,i$.
--
--   The worst-case cost of a strategy is thus the largest subsolution and the smallest supersolution of its evaluation recursion. Any family satisfying the inequalities certifies a bound on the guaranteed (worst-case over nature) expected cost of the strategy.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: worst-case evaluation recursion (13.3.4), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policy_comparison_principle {n m N : ℕ} (M : Robust.Model n m N)
    (u : Robust.Control n m N) (w : ℕ → Fin n → ℝ) :
    ((∀ t, N ≤ t → ∀ i, w t i ≤ M.terminal i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i ≤ Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))) →
      ∀ (t : ℕ) (i : Fin n), w t i ≤ Robust.policyValue M u t i) ∧
    ((∀ t, N ≤ t → ∀ i, M.terminal i ≤ w t i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1)) ≤ w t i) →
      ∀ (t : ℕ) (i : Fin n), Robust.policyValue M u t i ≤ w t i) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
