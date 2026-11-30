-- Prove2me | Theorems.hex_64.hex_90.Thm_RobustOpt2009_RobustMDP_RobustDP_greedy_worstRows_saddle_point
-- name    : RobustOpt2009.RobustMDP.RobustDP.greedy_worstRows_saddle_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:45.384018+00:00
-- url     : https://prove2.me/theorems/649021cd-c4b4-5acb-8c43-81596156a746
-- title:
--   (13.3.2)–(13.3.3) form a saddle point: $C(u^*,P)\le C(u^*,P^*)=q^\top v_t\le C(u,P^*)$
-- statement:
--   The optimal control policy (13.3.2) and the worst-case nature policy (13.3.3) of Theorem 13.3.1 form a saddle point of the robust control game.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. Let $v_t$ be the robust Bellman recursion (13.3.1). Let $u^*$ be a control policy satisfying the greedy rule (13.3.2), and $P^*$ an admissible nature policy satisfying the worst-row rule (13.3.3). For a control policy $u$, an admissible nature policy $P$, a stage $t$ and a weighting $q\ge0$ of the states at time $t$, let $C_t(u,P;q)$ be the expected control cost from stage $t$ through $N$. Then:
--
--   1. $C_t(u^*,P^*;q)=\sum_i q_i\,v_t(i)$;
--   2. for every admissible nature policy $P$, $C_t(u^*,P;q)\le C_t(u^*,P^*;q)$;
--   3. for every control policy $u$, $C_t(u^*,P^*;q)\le C_t(u,P^*;q)$.
--
--   In other words,
--
--   $$
--   C_t(u^*,P;q)\ \le\ C_t(u^*,P^*;q)=q^\top v_t\ \le\ C_t(u,P^*;q)\qquad\text{for all }u,\ P .
--   $$
--
--   Neither player can improve by deviating unilaterally. The pair $(u^*,P^*)$ is therefore an equilibrium of the zero-sum game between the controller and nature, and its value is $q^\top v_t$. For $t=0$ and $q=q_0$ this is the optimal value $\psi_N=q_0^\top v_0$ of Theorem 13.3.1.
--
--   **Formalization Note.** (13.3.2) is `Robust.Greedy`, (13.3.3) is `Robust.WorstRows`, and $C_t$ is `Robust.costFrom`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, optimal control policy (13.3.2), worst-case nature policy (13.3.3) and optimal value psi_N = q_0^T v_0, p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem greedy_worstRows_saddle_point {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (uS : Robust.Control n m N) (huS : Robust.Greedy M uS)
    (PS : Robust.Nature M) (hPS : Robust.WorstRows M PS)
    (t : ℕ) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    Robust.costFrom M.toData uS PS.val t q = ∑ i, q i * Robust.robustValue M t i ∧
    (∀ P : Robust.Nature M,
      Robust.costFrom M.toData uS P.val t q ≤ Robust.costFrom M.toData uS PS.val t q) ∧
    (∀ u : Robust.Control n m N,
      Robust.costFrom M.toData uS PS.val t q ≤ Robust.costFrom M.toData u PS.val t q) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
