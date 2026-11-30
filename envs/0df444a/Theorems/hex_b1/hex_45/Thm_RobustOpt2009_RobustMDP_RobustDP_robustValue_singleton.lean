-- Prove2me | Theorems.hex_b1.hex_45.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_singleton
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:21.301136+00:00
-- url     : https://prove2.me/theorems/b145befb-21e5-50a4-aa73-142fea3d9d84
-- title:
--   Singleton uncertainty sets: robust recursion (13.3.1) = classical Bellman recursion
-- statement:
--   Without uncertainty, the robust Bellman recursion reduces to the classical Bellman recursion.
--
--   Consider the finite-horizon robust Markov decision model with $n$ states, $m$ actions and horizon $N$. Suppose every uncertainty set is a single transition row:
--
--   $$
--   \mathcal P_t(i,a)=\{p_t(i,a)\},
--   $$
--
--   where $p_t(i,a)$ is a probability vector on the states. Then the robust Bellman recursion (13.3.1) is the standard dynamic programming recursion of the nominal Markov decision process:
--
--   $$
--   v_t(i)=\min_a\Big(c_t(i,a)+\sum_j p_t(i,a)_j\,v_{t+1}(j)\Big)\quad (t<N),\qquad v_t=c_N\quad(t\ge N).
--   $$
--
--   So Theorem 13.3.1 contains classical finite-horizon dynamic programming as the special case of trivial uncertainty sets. This is the nominal model against which the robust policy is compared in the numerical example of Section 13.3.
--
--   **Formalization Note.** The singleton sets are encoded by a transition array `P : Robust.Transition n m N` with `M.rows t i a = {P t i a}`. The model structure already requires the rows to lie in the probability simplex.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1), p. 350 (Theorem 13.3.1 'extends Bellman's Dynamic Programming'); nominal policy in Example 13.1.1 continued, pp. 352-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_singleton {n m N : ℕ} (M : Robust.Model n m N)
    (P : Robust.Transition n m N) (hrows : ∀ t i a, M.rows t i a = {P t i a}) :
    (∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, P ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) ∧
    (∀ t : ℕ, N ≤ t → Robust.robustValue M t = M.terminal) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
