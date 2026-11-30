-- Prove2me | Theorems.hex_83.hex_2a.Thm_RobustOpt2009_RobustMDP_RobustDP_state_worst_case_values
-- name    : RobustOpt2009.RobustMDP.RobustDP.state_worst_case_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:21.924275+00:00
-- url     : https://prove2.me/theorems/832aa1d7-9dd7-595f-b234-637526bd96a4
-- title:
--   $v^u_t(i)=\max_P C_t(u,P;e_i)$ and $v_t(i)=\max_P\min_u C_t(u,P;e_i)$
-- statement:
--   This lemma gives the state-wise meaning of the two value recursions of Theorem 13.3.1 from nature's side.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. For a control policy $u$, an admissible nature policy $P$, a stage $t$ and a state $i$, let $C_t(u,P;e_i)$ be the expected control cost from stage $t$ through $N$ when at time $t$ the system is at state $i$. Here $e_i$ is the point mass at $i$. Let $v_t$ be the robust Bellman recursion (13.3.1), and $v^u_t$ the worst-case value recursion (13.3.4) of the strategy $u$. Then for every stage $t$ and state $i$:
--
--   1. For every strategy $u$, $v^u_t(i)$ is the largest expected cost nature can inflict on $u$:
--   $$
--   v^u_t(i)=\max_P\ C_t(u,P;e_i).
--   $$
--   2. $v_t(i)$ is the best guaranteed cost of nature against a best-responding controller:
--   $$
--   v_t(i)=\max_P\ \min_u\ C_t(u,P;e_i).
--   $$
--
--   Both maxima are attained. In part 2 a maximizer is a worst-case nature policy of the form (13.3.3).
--
--   Part 1 is the statement of Theorem 13.3.1 that the recursion (13.3.4) "provides the worst-case value function $v^u$ for the strategy $u$". Part 2 says that the worst-case nature policy (13.3.3) is optimal for nature, at every state.
--
--   **Formalization Note.** $e_i$ is `Robust.pointMass i`. The inner minimum over the finitely many control policies is `sInf`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, p. 350: worst-case nature policy (13.3.3), and recursion (13.3.4) 'provides the worst-case value function v^u for the strategy u'. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem state_worst_case_values {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (t : ℕ) (i : Fin n) :
    (∀ u : Robust.Control n m N,
      IsGreatest (Set.range fun P : Robust.Nature M =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i))
        (Robust.policyValue M u t i)) ∧
    IsGreatest (Set.range fun P : Robust.Nature M =>
        sInf (Set.range fun u : Robust.Control n m N =>
          Robust.costFrom M.toData u P.val t (Robust.pointMass i)))
      (Robust.robustValue M t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
