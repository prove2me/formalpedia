-- Prove2me | Theorems.hex_59.hex_4b.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_rows
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_mono_rows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:38:25.043604+00:00
-- url     : https://prove2.me/theorems/594bca23-dfa8-580b-a1e3-efcaee100011
-- title:
--   Robust Bellman values are monotone in the uncertainty sets
-- statement:
--   Enlarging the uncertainty sets can only increase the robust Bellman values.
--
--   Let $\mathcal M$ and $\mathcal M'$ be two finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. They share the same stage costs $c_t(i,a)$ and terminal cost $c_N$. Their uncertainty sets satisfy
--
--   $$
--   \mathcal P_t(i,a)\subseteq\mathcal P'_t(i,a)\qquad\text{for all } t<N,\ i,\ a,
--   $$
--
--   and all of these sets are nonempty, closed and contained in the probability simplex. Let $v_t$ and $v'_t$ be the robust Bellman recursions (13.3.1) of the two models. For a control policy $u$, let $v^u_t$ and $v'^u_t$ be the worst-case value functions (13.3.4) of $u$ in the two models. Then for every stage $t$ and every policy $u$,
--
--   $$
--   v_t\le v'_t\qquad\text{and}\qquad v^u_t\le v'^u_t\qquad\text{(componentwise)}.
--   $$
--
--   In particular, taking $\mathcal P_t(i,a)=\{p^{\mathrm{nom}}_t(i,a)\}$ to be a single nominal transition row, the nominal dynamic-programming values never exceed the robust ones. Robust values are thus a conservative (upper) estimate of the cost under any model inside the uncertainty set, as in the safe-approximation discussion around (13.2.3).
--
--   **Formalization Note.** The two models are `Robust.Model`s with equal underlying `Data` (costs and terminal cost). Inequalities between value functions are pointwise on `Fin n → ℝ`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3: recursions (13.3.1) and (13.3.4), p. 350; remark after the proof on the dependence of the recursion on the sets P^a_ti only through row maxima, p. 351; safe approximation (13.2.3), p. 349. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_mono_rows {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData)
    (hrows : ∀ t i a, M.rows t i a ⊆ M'.rows t i a) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ (u : Robust.Control n m N) (t : ℕ), Robust.policyValue M u t ≤ Robust.policyValue M' u t) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
