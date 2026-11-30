-- Prove2me | Theorems.hex_cf.hex_b8.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_convex_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_convex_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:01:50.91013+00:00
-- url     : https://prove2.me/theorems/cfb8f9bf-33b8-5c33-a2d0-b69a417fb894
-- title:
--   Worst-case strategy values (13.3.4) are convex in the cost data
-- statement:
--   The worst-case value of a fixed strategy is a convex function of the cost data.
--
--   Let $\mathcal M_0$, $\mathcal M_1$ and $\mathcal M$ be finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. They share the same uncertainty sets $\mathcal P_t(i,a)$ (nonempty, closed, inside the probability simplex). Let $\lambda\in[0,1]$, and suppose the costs of $\mathcal M$ are the convex combination of those of $\mathcal M_0$ and $\mathcal M_1$:
--
--   $$
--   c_t=\lambda c^{0}_t+(1-\lambda)c^{1}_t\quad(t<N),\qquad c_N=\lambda c^{0}_N+(1-\lambda)c^{1}_N .
--   $$
--
--   Fix a control strategy $u$, and let $v^u$, $v^{0,u}$, $v^{1,u}$ be its worst-case value functions in the three models, given by the recursion (13.3.4). Then for every stage $t$ and every state $i$,
--
--   $$
--   v^u_t(i)\ \le\ \lambda\,v^{0,u}_t(i)+(1-\lambda)\,v^{1,u}_t(i).
--   $$
--
--   The worst-case cost of a strategy is a maximum over nature's choices of expected costs, each linear in the cost data. Accordingly, the robust evaluation (13.3.4) is convex in the costs: hedging against uncertainty in the transitions makes the cost-to-go a convex, rather than linear, function of the cost data.
--
--   **Formalization Note.** The weight $\lambda$ is written `l` (since `λ` is a Lean keyword). The recursion (13.3.4) is `Robust.policyValue`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case value recursion (13.3.4) for a given strategy u, p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_convex_costs {n m N : ℕ} (M M0 M1 : Robust.Model n m N)
    (h0 : M0.rows = M.rows) (h1 : M1.rows = M.rows) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hc : ∀ t i a, M.cost t i a = l * M0.cost t i a + (1 - l) * M1.cost t i a)
    (hT : ∀ i, M.terminal i = l * M0.terminal i + (1 - l) * M1.terminal i)
    (u : Robust.Control n m N) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.policyValue M u t i ≤
        l * Robust.policyValue M0 u t i + (1 - l) * Robust.policyValue M1 u t i := by sorry

end RobustOpt2009.RobustMDP.RobustDP
