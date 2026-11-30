-- Prove2me | Theorems.hex_4b.hex_fc.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_interval
-- name    : RobustOpt2009.RobustMDP.RobustDP.robustValue_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:01.125646+00:00
-- url     : https://prove2.me/theorems/4bfc1ef9-ced9-51e7-975d-79a9b3d76d91
-- title:
--   Two-state interval uncertainty: $v_t=\min_a(c+\text{nominal step}+\delta|v_{t+1}(0)-v_{t+1}(1)|)$
-- statement:
--   For two-state models with interval uncertainty, as in the weather model of the flight example, the robust Bellman recursion (13.3.1) has an explicit form.
--
--   Consider a finite-horizon robust Markov decision model with two states $\{0,1\}$, $m$ actions and horizon $N$. Suppose that for every stage $t<N$, state $i$ and action $a$, the probability of moving to state $0$ is known only to lie in the interval $|p-p^n_t(i,a)|\le\delta_t(i,a)$ around a nominal value, with
--
--   $$
--   0\le\delta_t(i,a)\le\min\{p^n_t(i,a),\,1-p^n_t(i,a)\}.
--   $$
--
--   That is,
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\}.
--   $$
--
--   Then for $t<N$ the robust values satisfy
--
--   $$
--   v_t(i)=\min_a\Big(c_t(i,a)+p^n_t(i,a)\,v_{t+1}(0)+\big(1-p^n_t(i,a)\big)\,v_{t+1}(1)+\delta_t(i,a)\,\big|v_{t+1}(0)-v_{t+1}(1)\big|\Big).
--   $$
--
--   So each step of the robust recursion is the nominal Bellman step plus a robustness premium $\delta\,|v_{t+1}(0)-v_{t+1}(1)|$. The robust routing policy of the flight example is computed by exactly this recursion, applied to the weather component of the state.
--
--   **Formalization Note.** The model is a `Robust.Model 2 m N` whose rows are the interval sets. Nominal probabilities and radii are arrays indexed by stage, state and action.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.1), p. 350; Example 13.1.1 continued, p. 352 (weather uncertainty box with delta <= min[p^n, 1-p^n]). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem robustValue_interval {m N : ℕ} (M : Robust.Model 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (t : ℕ) (h : t < N) (i : Fin 2) :
    Robust.robustValue M t i =
      ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a +
        (pn ⟨t, h⟩ i a * Robust.robustValue M (t + 1) 0 +
          (1 - pn ⟨t, h⟩ i a) * Robust.robustValue M (t + 1) 1 +
          δ ⟨t, h⟩ i a * |Robust.robustValue M (t + 1) 0 - Robust.robustValue M (t + 1) 1|)) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
