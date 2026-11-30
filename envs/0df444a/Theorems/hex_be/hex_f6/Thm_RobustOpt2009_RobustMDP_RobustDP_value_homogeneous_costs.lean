-- Prove2me | Theorems.hex_be.hex_f6.Thm_RobustOpt2009_RobustMDP_RobustDP_value_homogeneous_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_homogeneous_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:20:18.380415+00:00
-- url     : https://prove2.me/theorems/bef69dd0-6786-4ff4-ab1f-460a978a2d5a
-- title:
--   Robust and worst-case values are positively homogeneous in the costs
-- statement:
--   The robust value function of the finite-horizon recursion (13.3.1) and the worst-case value of a fixed strategy (13.3.4) are positively homogeneous in the cost data.
--
--   Let $M$ and $M'$ be two finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. Assume they share the same uncertainty sets $\mathcal P_t(i,a)$, and that for a scalar $c\ge0$,
--
--   $$
--   c'_t(i,a)=c\,c_t(i,a),\qquad c'_N(i)=c\,c_N(i)\qquad\text{for all } t,i,a.
--   $$
--
--   Then for every stage $t$, every state $i$ and every control strategy $u$:
--
--   1. $v'^{*}_t(i)=c\,v^*_t(i)$ for the robust values of (13.3.1);
--   2. $v'^{u}_t(i)=c\,v^u_t(i)$ for the worst-case values of $u$ from (13.3.4).
--
--   Together with the shift property (adding $\kappa$ to the terminal cost adds $\kappa$ to the values), this shows the robust Bellman operator is positively homogeneous and translation-equivariant. Rescaling the cost unit, for example from minutes of delay to hours in the flight example, rescales the robust values and leaves the optimal policies unchanged.
--
--   **Formalization Note.** The case $m=0$ is included: the empty infimum is $0$ in Lean's real numbers and scales trivially.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3, recursions (13.3.1) and (13.3.4), Theorem 13.3.1, pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_homogeneous_costs {n m N : ℕ} (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (c : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ t i a, M'.cost t i a = c * M.cost t i a)
    (hT : ∀ i, M'.terminal i = c * M.terminal i) :
    (∀ (t : ℕ) (i : Fin n), Robust.robustValue M' t i = c * Robust.robustValue M t i) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ) (i : Fin n),
      Robust.policyValue M' u t i = c * Robust.policyValue M u t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
