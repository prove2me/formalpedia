-- Prove2me | Theorems.hex_d6.hex_52.Thm_RobustOpt2009_RobustMDP_expected_cost_lp_imported
-- name    : RobustOpt2009.RobustMDP.expected_cost_lp_imported
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:14:22.103685+00:00
-- url     : https://prove2.me/theorems/d65267f6-eb54-4046-a736-11de1f440119
-- title:
--   Theorem 13.1.2 — LO representation of finite-horizon expected cost
-- statement:
--   This is the statement of [the mission milestone](https://prove2.me/theorems/62c5ba30-78cd-4c8a-85bf-362bec91a32e) with identical types. It imports the definitions from the module `RobustOpt2009_RobustMDP_FixedPolicy` instead of declaring them inline, because the verifier cannot check statements whose formal statement declares definitions.
--
--   Let $X$ and $A$ be finite nonempty sets, $N$ a finite horizon, $c_t(i,a)$ arbitrary real stage costs, and $c_N(i)$ terminal costs. Fix a deterministic Markov policy $u$, transition probability rows $p_{ti}^a$, and an initial probability distribution $q_0$. Let $C_N(u,p)$ be the expected total cost, computed from the forward state distributions. Then
--   $$C_N(u,p)=\max_{v_0,\ldots,v_{N-1}}\left\{q_0^Tv_0:\ v_t(i)\le c_t(i,u_t(i))+\sum_jp_{ti}^{u_t(i)}(j)v_{t+1}(j)\quad(0\le t<N,\ i\in X)\right\},$$
--   where $v_N=c_N$, and the maximum is attained.
--
--   This identifies fixed-policy expected cost with the value of a linear optimization problem.
--
--   **Formalization Note** Attainment and the upper-bound property are stated together with `IsGreatest`. The forward-distribution definition implements (13.1.3)–(13.1.4), independently of the LP. Nonempty finite states and actions are represented by `Fin n` and `Fin m`; $N=0$ is permitted and gives terminal expected cost. No positivity of costs or full support of $q_0$ is assumed.
-- source:
--   Ben-Tal, El Ghaoui and Nemirovski, Robust Optimization, Princeton University Press, 2009, DOI 10.1515/9781400831050, Theorem 13.1.2, printed p. 345 (PDF p. 371).

import Definitions.hex_cd.hex_fc.Def_RobustOpt2009_RobustMDP_FixedPolicy

namespace RobustOpt2009.RobustMDP

theorem expected_cost_lp_imported {n m N : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (D : FixedPolicy.Data n m N) (u : FixedPolicy.Control n m N)
    (P : FixedPolicy.Transition n m N)
    (hP : ∀ t i a, P t i a ∈ stdSimplex ℝ (Fin n))
    (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n)) :
    IsGreatest
      {x : ℝ | ∃ v : Fin (N + 1) → Fin n → ℝ,
        v (Fin.last N) = D.terminal ∧
        (∀ (t : Fin N) (i : Fin n), v t.castSucc i ≤
          D.cost t i (u t i) + ∑ j, P t i (u t i) j * v t.succ j) ∧
        x = ∑ i, q i * v 0 i}
      (FixedPolicy.costFrom D u P 0 q) := by sorry

end RobustOpt2009.RobustMDP
