-- Prove2me | Theorems.hex_54.hex_1a.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_explicit_saddle_point
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_explicit_saddle_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:05:45.327175+00:00
-- url     : https://prove2.me/theorems/541ad200-db32-5fb6-8b43-8c871708824f
-- title:
--   Interval uncertainty: explicit saddle point (greedy control, bang-bang nature)
-- statement:
--   For two-state interval uncertainty, the finite-horizon robust control problem has an explicit saddle point. It consists of the greedy optimal control strategy of Theorem 13.3.1 paired with nature's bang-bang worst-case transition policy.
--
--   Consider a finite-horizon robust Markov decision model with two states $\{0,1\}$, $m\ge1$ actions and horizon $N$. Its uncertainty sets are
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),1-p^n_t(i,a)\}.
--   $$
--
--   Let $v^*$ be the robust value function of the backward recursion (13.3.3), and let $u^*$ be a control strategy that is greedy with respect to it. Define nature's policy
--
--   $$
--   P^*_t(i,a)=\begin{cases}\big(p^n_t(i,a)+\delta_t(i,a),\,1-p^n_t(i,a)-\delta_t(i,a)\big), & v^*_{t+1}(0)\ge v^*_{t+1}(1),\\ \big(p^n_t(i,a)-\delta_t(i,a),\,1-p^n_t(i,a)+\delta_t(i,a)\big), & \text{otherwise}.\end{cases}
--   $$
--
--   Then $P^*$ is admissible. For every stage $t$ and every initial weighting $q\ge0$, writing $C_t(u,P;q)$ for the expected cost-to-go:
--
--   1. $C_t(u^*,P^*;q)=\sum_i q_i\,v^*_t(i)$;
--   2. $C_t(u^*,P;q)\le C_t(u^*,P^*;q)$ for every admissible nature policy $P$;
--   3. $C_t(u^*,P^*;q)\le C_t(u,P^*;q)$ for every control strategy $u$.
--
--   So $(u^*,P^*)$ is a saddle point of the game between controller and nature. Its value is the robust value. Both players' optimal strategies are explicit, as in the flight example of Section 13.3.
--
--   **Formalization Note.** $P^*$ is given inline by `let`. The cost $C_t$ is `Robust.costFrom` on the model's data.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1 and recursion (13.3.3), pp. 349-350; Example 13.1.1 continued, pp. 352-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_explicit_saddle_point {m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model 2 m N)
    (uS : Robust.Control 2 m N) (huS : Robust.Greedy M uS)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.robustValue M (t.val + 1) 1 ≤ Robust.robustValue M (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    (∀ t i a, P t i a ∈ M.rows t i a) ∧
      ∀ (t : ℕ) (q : Fin 2 → ℝ), (∀ i, 0 ≤ q i) →
        Robust.costFrom M.toData uS P t q = ∑ i, q i * Robust.robustValue M t i ∧
        (∀ P' : Robust.Nature M,
          Robust.costFrom M.toData uS P'.val t q ≤ Robust.costFrom M.toData uS P t q) ∧
        (∀ u : Robust.Control 2 m N,
          Robust.costFrom M.toData uS P t q ≤ Robust.costFrom M.toData u P t q) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
