-- Prove2me | Theorems.hex_ce.hex_f7.Thm_RobustOpt2009_RobustMDP_RobustDP_big_M_penalty
-- name    : RobustOpt2009.RobustMDP.RobustDP.big_M_penalty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:40.14566+00:00
-- url     : https://prove2.me/theorems/cef78919-9cce-4efd-95a6-ee0ce965be48
-- title:
--   Big-$M$ penalties: sufficiently penalized actions are never chosen by the robust Bellman recursion
-- statement:
--   This justifies the "big $M$" device of the flight example: forbidden actions are modelled by a large cost $M$ instead of being removed. If the penalty exceeds the cost of an alternative action by more than the spread of the continuation value, the robust Bellman recursion (13.3.1) never selects the penalized action.
--
--   Consider a finite-horizon robust Markov decision model with nonempty uncertainty sets $\mathcal P_t(i,a)\subseteq\Delta_n$. Write
--
--   $$
--   Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp_jv_j .
--   $$
--
--   Fix a stage $t<N$, a state $i$, actions $a,b$, and bounds $L\le U$.
--
--   1. If $L\le v_j\le U$ for all $j$ and $c_t(i,b)+(U-L)<c_t(i,a)$, then $Q_t(i,b;v)<Q_t(i,a;v)$.
--   2. If moreover the robust values satisfy $L\le v^*_{t+1}(j)\le U$ for all $j$, and $c_t(i,b)+(U-L)<c_t(i,a)$, then every control strategy $u$ that is greedy for (13.3.1), in the sense of (13.3.2), has $u_t(i)\ne a$.
--
--   In the flight example, forbidden moves out of the grid and the "stay" action away from the destination receive cost $M$. By item 2, once $M$ exceeds the cost of an allowed move plus the range of the robust values, the robust optimal policy never uses a forbidden action.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1) and rule (13.3.2), pp. 349-350; Example 13.1.1 continued, modelling of forbidden actions via the large cost M, pp. 353-354. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem big_M_penalty {n m N : ℕ} (M : Robust.Model n m N) (t : Fin N) (i : Fin n)
    (a b : Fin m) (L U : ℝ) :
    (∀ v : Fin n → ℝ, (∀ j, L ≤ v j ∧ v j ≤ U) →
      M.cost t i b + (U - L) < M.cost t i a →
      Robust.actionValue M t i b v < Robust.actionValue M t i a v) ∧
    (∀ u : Robust.Control n m N, Robust.Greedy M u →
      (∀ j, L ≤ Robust.robustValue M (t.val + 1) j ∧ Robust.robustValue M (t.val + 1) j ≤ U) →
      M.cost t i b + (U - L) < M.cost t i a → u t i ≠ a) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
