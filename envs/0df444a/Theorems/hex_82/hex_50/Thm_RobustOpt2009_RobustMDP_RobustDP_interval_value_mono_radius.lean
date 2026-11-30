-- Prove2me | Theorems.hex_82.hex_50.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_value_mono_radius
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_value_mono_radius
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:15:47.644101+00:00
-- url     : https://prove2.me/theorems/8250ac1d-2b34-5c67-9310-9873f3efb7ee
-- title:
--   Interval uncertainty: robust values are nondecreasing in the radius $\delta$
-- statement:
--   Larger uncertainty intervals lead to larger robust values. This is the qualitative effect behind the comparison of nominal and robust routing in the flight example.
--
--   Consider two finite-horizon robust Markov decision models $\mathcal M,\mathcal M'$ with two states $\{0,1\}$, $m$ actions, horizon $N$, and the same costs. Their uncertainty sets are intervals around the same nominal transition probabilities $p^n_t(i,a)$, with radii $\delta_t(i,a)\le\delta'_t(i,a)$:
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad \mathcal P'_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta'_t(i,a)\}.
--   $$
--
--   Then, componentwise for every stage $t$ and every control strategy $u$,
--
--   $$
--   v_t\le v'_t\qquad\text{and}\qquad v^u_t\le v'^u_t,
--   $$
--
--   where $v,v'$ are the robust Bellman recursions (13.3.1) and $v^u,v'^u$ the worst-case strategy values (13.3.4) of the two models.
--
--   In particular, taking $\delta\equiv0$ (the nominal model) and $\delta'\equiv0.075$ as in the numerical study of the example, the nominal optimal costs never exceed the robust optimal costs. Likewise, every strategy's worst-case cost grows with the uncertainty radius.
--
--   **Formalization Note.** The two models are `Robust.Model 2 m N` with equal underlying `Data`. Their rows are the interval sets with radii `δ` and `δ'`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursions (13.3.1) and (13.3.4), p. 350; Example 13.1.1 continued, pp. 352-353 (uncertainty box with radii delta_g, delta_b; numerical results with delta = 0.075 vs nominal). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_value_mono_radius {m N : ℕ} (M M' : Robust.Model 2 m N)
    (hD : M'.toData = M.toData) (pn δ δ' : Fin N → Fin 2 → Fin m → ℝ)
    (hδδ' : ∀ t i a, δ t i a ≤ δ' t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (hrows' : ∀ t i a, M'.rows t i a = {p | |p 0 - pn t i a| ≤ δ' t i a ∧ p 1 = 1 - p 0}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control 2 m N) (t : ℕ), Robust.policyValue M u t ≤ Robust.policyValue M' u t) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
