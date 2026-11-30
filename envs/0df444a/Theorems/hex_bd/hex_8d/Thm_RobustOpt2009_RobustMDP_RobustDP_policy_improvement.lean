-- Prove2me | Theorems.hex_bd.hex_8d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_improvement
-- name    : RobustOpt2009.RobustMDP.RobustDP.policy_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:30:49.440956+00:00
-- url     : https://prove2.me/theorems/bd8d9b77-46eb-58da-88b0-822987542926
-- title:
--   Robust policy improvement: greedy w.r.t. $v^u$ never increases the worst-case cost
-- statement:
--   Robust policy improvement: making a strategy greedy with respect to its own worst-case value function never increases the worst-case cost.
--
--   Consider a finite-horizon robust Markov decision model with uncertainty sets $\mathcal P_t(i,a)$, and write
--
--   $$
--   Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j).
--   $$
--
--   Let $u$ be a control strategy with worst-case value function $v^u$ from (13.3.4). Let $u'$ be any strategy that is greedy with respect to $v^u$:
--
--   $$
--   Q_t\big(i,u'_t(i);v^u_{t+1}\big)\le Q_t\big(i,a;v^u_{t+1}\big)\qquad\text{for all } t<N,\ i,\ a.
--   $$
--
--   Then $v^{u'}_t\le v^u_t$ componentwise for every stage $t$.
--
--   This is the robust counterpart of the policy improvement step of policy iteration. It complements the backward recursion of Theorem 13.3.1: starting from any strategy, the improvement step built from rule (13.3.2) and the evaluation recursion (13.3.4) never makes the worst-case cost worse.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: greedy rule (13.3.2) and worst-case value recursion (13.3.4) ('the effect of uncertainty on a given strategy'), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policy_improvement {n m N : ℕ} (M : Robust.Model n m N) (u u' : Robust.Control n m N)
    (hu' : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u' t i) (Robust.policyValue M u (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.policyValue M u (t.val + 1))) :
    ∀ t : ℕ, Robust.policyValue M u' t ≤ Robust.policyValue M u t := by sorry

end RobustOpt2009.RobustMDP.RobustDP
