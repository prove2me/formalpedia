-- Prove2me | Theorems.hex_cc.hex_b2.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_singleton
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:49:25.313622+00:00
-- url     : https://prove2.me/theorems/ccb28c1e-f9ff-5925-9b8a-9ed93f82d2bc
-- title:
--   Singleton uncertainty: recursion (13.3.4) = classical policy evaluation
-- statement:
--   Without uncertainty, the worst-case strategy evaluation (13.3.4) reduces to classical policy evaluation.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Suppose every uncertainty set is a single transition row, $\mathcal P_t(i,a)=\{p_t(i,a)\}$. Fix a control strategy $u=(u_0,\dots,u_{N-1})$. Then its worst-case value function $v^u$, given by the recursion (13.3.4), satisfies the classical policy-evaluation equations of the nominal Markov chain:
--
--   $$
--   v^u_t(i)=c_t(i,u_t(i))+\sum_j p_t(i,u_t(i))_j\,v^u_{t+1}(j)\quad(t<N),\qquad v^u_t=c_N\quad(t\ge N).
--   $$
--
--   So, for trivial uncertainty sets, the recursion (13.3.4) used in Theorem 13.3.1 to measure the effect of uncertainty on a strategy is the expected cost-to-go of the strategy in the nominal model. This is the quantity reported for the nominal policy in the numerical illustration of Section 13.3.
--
--   **Formalization Note.** The singleton sets are encoded by a transition array `P : Robust.Transition n m N` with `M.rows t i a = {P t i a}`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.4), p. 350; nominal policy in Example 13.1.1 continued, pp. 352-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_singleton {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (P : Robust.Transition n m N) (hrows : ∀ t i a, M.rows t i a = {P t i a}) :
    (∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.policyValue M u t i =
        M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
          ∑ j, P ⟨t, h⟩ i (u ⟨t, h⟩ i) j * Robust.policyValue M u (t + 1) j) ∧
    (∀ t : ℕ, N ≤ t → Robust.policyValue M u t = M.terminal) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
