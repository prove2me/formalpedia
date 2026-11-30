-- Prove2me | Theorems.hex_7c.hex_47.Thm_RobustOpt2009_RobustMDP_RobustDP_absorbing_destination_value
-- name    : RobustOpt2009.RobustMDP.RobustDP.absorbing_destination_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:20:55.467501+00:00
-- url     : https://prove2.me/theorems/7c47878d-e16e-501d-b1ce-0dbd2241c239
-- title:
--   Nonnegative costs give nonnegative robust values; a zero-cost absorbing destination has robust value 0
-- statement:
--   In a robust Markov decision model with nonnegative costs, all robust values of the recursion (13.3.1) are nonnegative. A zero-cost absorbing destination has robust value zero at every stage. This is the structure of the destination $D$ in the flight example.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Its uncertainty sets $\mathcal P_t(i,a)$ are nonempty subsets of the simplex. Assume:
--
--   1. all stage costs and terminal costs are nonnegative: $c_t(i,a)\ge0$ and $c_N(i)\ge0$;
--   2. there are a state $d$ and an action $a_0$ ("stay") with $c_t(d,a_0)=0$ for all $t$ and $c_N(d)=0$;
--   3. $d$ is absorbing under $a_0$ whatever nature does: $\mathcal P_t(d,a_0)\subseteq\{\delta_d\}$ for all $t$, where $\delta_d$ is the point mass at $d$.
--
--   Then for all stages $t$:
--
--   $$
--   v^*_t(i)\ge0\quad\text{for every state } i,\qquad v^*_t(d)=0.
--   $$
--
--   In the flight example, the destination $D$ (in either weather state) has zero cost for the action "stay", every other action at $D$ costs $M$, and the terminal cost at $D$ is $0$. The lemma confirms that once the plane has reached $D$, the robust cost-to-go vanishes.
--
--   **Formalization Note.** Because the uncertainty sets are nonempty, condition 3 forces $\mathcal P_t(d,a_0)=\{\delta_d\}$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1), pp. 349-350; Example 13.1.1 continued, costs and terminal costs at the destination D (action a = 0 'stay at destination', c_t((D,s),0) = 0, terminal cost 0 at D), pp. 353-354. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem absorbing_destination_value {n m N : ℕ} (M : Robust.Model n m N) (d : Fin n) (a0 : Fin m)
    (hc : ∀ t i a, 0 ≤ M.cost t i a) (hT : ∀ i, 0 ≤ M.terminal i) (hTd : M.terminal d = 0)
    (hcd : ∀ t, M.cost t d a0 = 0) (habs : ∀ t, M.rows t d a0 ⊆ {Robust.pointMass d}) :
    (∀ (t : ℕ) (i : Fin n), 0 ≤ Robust.robustValue M t i) ∧
      ∀ t : ℕ, Robust.robustValue M t d = 0 := by sorry

end RobustOpt2009.RobustMDP.RobustDP
