-- Prove2me | Theorems.hex_b5.hex_3f.Thm_RobustOpt2009_RobustMDP_RobustDP_time_shift
-- name    : RobustOpt2009.RobustMDP.RobustDP.time_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:52:06.136548+00:00
-- url     : https://prove2.me/theorems/b53f0651-c917-40bc-a9f1-43b5b822d5cd
-- title:
--   Time-shift invariance of the robust Bellman recursion
-- statement:
--   Time-shift invariance of the robust Bellman recursion: the robust value function at a given time depends only on the data of the remaining stages, not on the absolute time or on the total horizon.
--
--   Let $M$ be a finite-horizon robust Markov decision model with $n$ states, $m$ actions, horizon $N$, stage costs $c_t(i,a)$, terminal cost $c_N$ and rectangular uncertainty sets $\mathcal P_t(i,a)\subseteq\Delta_n$. Let $M'$ be a second model with the same states and actions, horizon $N+k$, and data $c'_s,\mathcal P'_s,c'_{N+k}$. Assume that $M'$ coincides with $M$ delayed by $k$ periods:
--
--   $$
--   c'_{t+k}=c_t,\qquad \mathcal P'_{t+k}(i,a)=\mathcal P_t(i,a)\quad(t<N),\qquad c'_{N+k}=c_N .
--   $$
--
--   Let $v^*$, $v'^*$ be the robust value functions of (13.3.1), and $v^u$, $v'^{u'}$ the worst-case values of fixed strategies from (13.3.4). Then:
--
--   1. $v'^*_{t+k}=v^*_t$ for all $t\ge0$;
--   2. if a strategy $u'$ of $M'$ satisfies $u'_{t+k}=u_t$ for all $t<N$, then $v'^{u'}_{t+k}=v^u_t$ for all $t\ge0$.
--
--   In the time-varying model of Section 13.2, the first $k$ stages of $M'$ are arbitrary. The statement shows that the robust optimal cost-to-go and the worst-case cost of a policy from time $t+k$ are those of the residual problem: the problem started at time $t+k$ is itself a robust MDP of horizon $N-t$. This justifies evaluating the backward recursion on the remaining time window only, and in particular comparing problems with different horizons.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2 (time-varying uncertain MDP model) and Theorem 13.3.1: recursions (13.3.1), (13.3.4), pp. 347-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem time_shift {n m N k : ℕ} (M : Robust.Model n m N) (M' : Robust.Model n m (N + k))
    (hc : ∀ (t : ℕ) (h : t < N), M'.cost ⟨t + k, by omega⟩ = M.cost ⟨t, h⟩)
    (hr : ∀ (t : ℕ) (h : t < N), M'.rows ⟨t + k, by omega⟩ = M.rows ⟨t, h⟩)
    (hT : M'.terminal = M.terminal) :
    (∀ t : ℕ, Robust.robustValue M' (t + k) = Robust.robustValue M t) ∧
    (∀ (u : Robust.Control n m N) (u' : Robust.Control n m (N + k)),
      (∀ (t : ℕ) (h : t < N), u' ⟨t + k, by omega⟩ = u ⟨t, h⟩) →
      ∀ t : ℕ, Robust.policyValue M' u' (t + k) = Robust.policyValue M u t) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
