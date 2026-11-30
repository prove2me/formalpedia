-- Prove2me | Theorems.hex_55.hex_cd.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_lipschitz_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_lipschitz_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:30:58.160185+00:00
-- url     : https://prove2.me/theorems/55cdc5bc-414f-5141-bca1-027dcf08aed4
-- title:
--   Worst-case strategy values (13.3.4) are 1-Lipschitz in the costs
-- statement:
--   The worst-case value function of a fixed strategy depends Lipschitz-continuously on the cost data, with constant one per remaining stage.
--
--   Let $\mathcal M$ and $\mathcal M'$ be two finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. They have the same uncertainty sets $\mathcal P_t(i,a)$ (nonempty, closed, inside the probability simplex) and costs satisfying
--
--   $$
--   |c_t(i,a)-c'_t(i,a)|\le\varepsilon,\qquad |c_N(i)-c'_N(i)|\le\delta .
--   $$
--
--   Fix a control strategy $u$, and let $v^u_t$ and $v'^u_t$ be its worst-case value functions in the two models, defined by the backward recursion (13.3.4). Then for every stage $t$ and every state $i$,
--
--   $$
--   |v^u_t(i)-v'^u_t(i)|\le\delta+(N-t)_+\,\varepsilon .
--   $$
--
--   So evaluating the effect of uncertainty on a given strategy is stable under perturbations of the cost data. This is the fixed-strategy counterpart of the corresponding estimate for the optimal recursion (13.3.1).
--
--   **Formalization Note.** $(N-t)_+$ is natural-number subtraction `N - t`, cast to $\mathbb R$. The recursion (13.3.4) is `Robust.policyValue`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case value recursion (13.3.4) for a given strategy u, p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_lipschitz_costs {n m N : ℕ} (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (ε δ : ℝ)
    (hc : ∀ t i a, |M.cost t i a - M'.cost t i a| ≤ ε)
    (hT : ∀ i, |M.terminal i - M'.terminal i| ≤ δ) (u : Robust.Control n m N) :
    ∀ (t : ℕ) (i : Fin n),
      |Robust.policyValue M u t i - Robust.policyValue M' u t i| ≤ δ + ((N - t : ℕ) : ℝ) * ε := by sorry

end RobustOpt2009.RobustMDP.RobustDP
