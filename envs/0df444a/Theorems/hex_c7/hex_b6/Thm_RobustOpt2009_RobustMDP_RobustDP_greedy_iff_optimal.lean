-- Prove2me | Theorems.hex_c7.hex_b6.Thm_RobustOpt2009_RobustMDP_RobustDP_greedy_iff_optimal
-- name    : RobustOpt2009.RobustMDP.RobustDP.greedy_iff_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:44.860269+00:00
-- url     : https://prove2.me/theorems/c7b61901-4d44-5b52-8372-75c3d6b69fdd
-- title:
--   Rule (13.3.2) characterizes robust-optimal policies: Greedy $u\iff v^u_t=v_t\ \forall t$
-- statement:
--   The control policies produced by rule (13.3.2) are exactly the policies that are robust-optimal from every stage onward.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Let $v_t$ be the robust Bellman recursion (13.3.1). For a control policy $u=(u_0,\dots,u_{N-1})$, let $v^u_t$ be its worst-case value function, given by the recursion (13.3.4):
--
--   $$
--   v^u_t(i)=c_t(i,u_t(i))+\max_{p\in\mathcal P_t(i,u_t(i))}p^\top v^u_{t+1},\qquad v^u_N=c_N .
--   $$
--
--   **Theorem.** A control policy $u$ satisfies the greedy rule
--
--   $$
--   u_t(i)\in\operatorname*{argmin}_{a}\Big(c_t(i,a)+\max_{p\in\mathcal P_t(i,a)}p^\top v_{t+1}\Big)\qquad\text{for all } t<N \text{ and all states } i
--   $$
--
--   if and only if $v^u_t=v_t$ for every stage $t$.
--
--   Theorem 13.3.1 gives the "only if" direction: greedy policies are optimal. The converse shows that (13.3.2) is also necessary for a policy to be robust-optimal from every stage and every state onward. So rule (13.3.2) characterizes the subgame-perfect robust-optimal controls.
--
--   **Formalization Note.** `Robust.Greedy M u` encodes (13.3.2) as an inequality between action values at every stage, state and action. The equalities $v^u_t=v_t$ are equalities of functions `Fin n → ℝ` for every natural number $t$; for $t\ge N$ they hold trivially.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, optimal control rule (13.3.2) and worst-case value recursion (13.3.4), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem greedy_iff_optimal {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N) :
    Robust.Greedy M u ↔ ∀ t : ℕ, Robust.policyValue M u t = Robust.robustValue M t := by sorry

end RobustOpt2009.RobustMDP.RobustDP
