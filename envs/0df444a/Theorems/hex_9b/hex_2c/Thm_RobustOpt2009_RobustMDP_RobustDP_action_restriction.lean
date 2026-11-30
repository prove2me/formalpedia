-- Prove2me | Theorems.hex_9b.hex_2c.Thm_RobustOpt2009_RobustMDP_RobustDP_action_restriction
-- name    : RobustOpt2009.RobustMDP.RobustDP.action_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:19:19.664939+00:00
-- url     : https://prove2.me/theorems/9b2c5d0c-62b7-5e27-a262-f81a681fa645
-- title:
--   Restricting actions can only increase the robust value
-- statement:
--   Restricting the decision maker's actions can only increase the robust optimal cost-to-go, and relabelling actions (including duplicating them) does not change it.
--
--   Let $M$ be a finite-horizon robust Markov decision model with $n$ states, a nonempty action set $A=\{1,\dots,m\}$, horizon $N$, stage costs $c_t(i,a)$, terminal cost $c_N$ and uncertainty sets $\mathcal P_t(i,a)$. Let $A'=\{1,\dots,m'\}$ be another nonempty action set, and for every stage $t<N$ and state $i$ let $\varphi_{t,i}:A'\to A$ be a map. Define the model $M'$ with action set $A'$ by
--   $$
--   c'_t(i,a')=c_t\big(i,\varphi_{t,i}(a')\big),\qquad \mathcal P'_t(i,a')=\mathcal P_t\big(i,\varphi_{t,i}(a')\big),\qquad c'_N=c_N ,
--   $$
--   so that every action of $M'$ is an action of $M$ seen through $\varphi$. Let $v^*$ and $v'^*$ be the robust value functions of (13.3.1). Then:
--
--   1. $v^*_t(i)\le v'^*_t(i)$ for all $t$ and $i$;
--   2. if every $\varphi_{t,i}$ is surjective, then $v'^*_t=v^*_t$ for all $t$.
--
--   Part 1 says that forbidding actions — for instance the moves leading outside the grid in the flight-routing example — can only increase the guaranteed worst-case cost. Part 2 says that the robust Bellman recursion is insensitive to how actions are indexed: duplicating actions, or encoding the state-dependent sets of allowed actions through a common action set, does not affect the optimal value.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: robust backward recursion (13.3.1), pp. 349-350; Example 13.1.1 continued (forbidden control actions), pp. 351-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem action_restriction {n m m' N : ℕ} [Nonempty (Fin m)] [Nonempty (Fin m')]
    (M : Robust.Model n m N) (M' : Robust.Model n m' N) (φ : Fin N → Fin n → Fin m' → Fin m)
    (hc : ∀ t i a', M'.cost t i a' = M.cost t i (φ t i a'))
    (hr : ∀ t i a', M'.rows t i a' = M.rows t i (φ t i a'))
    (hT : M'.terminal = M.terminal) :
    (∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ Robust.robustValue M' t i) ∧
    ((∀ t i, Function.Surjective (φ t i)) →
      ∀ t : ℕ, Robust.robustValue M' t = Robust.robustValue M t) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
