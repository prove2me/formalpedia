-- Prove2me | Theorems.hex_c9.hex_8b.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_row_max
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_row_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:06:44.690131+00:00
-- url     : https://prove2.me/theorems/c98b1d5a-9da5-5ed5-a63d-649abf7566f4
-- title:
--   Interval uncertainty $|p-p^n|\le\delta$: robust step $=p^nv_g+(1-p^n)v_b+\delta|v_g-v_b|$
-- statement:
--   This is the robust Bellman step for the interval ("box") uncertainty model of the two-state weather chain in the flight-routing example of Section 13.3.
--
--   The weather has two states, good ($g$) and bad ($b$). The probability $p$ of moving to state $g$ is known only to lie in the uncertainty interval $|p-p^n|\le\delta$ around a nominal value $p^n$. The probability of moving to $b$ is $1-p$. As in the example, assume
--
--   $$
--   0\le\delta\le\min\{p^n,\,1-p^n\}.
--   $$
--
--   Let
--
--   $$
--   \mathcal S=\{(p,1-p): |p-p^n|\le\delta\}\subset\mathbb R^2 .
--   $$
--
--   **Theorem.**
--
--   1. $\mathcal S$ is a nonempty, closed subset of the probability simplex $\Delta_2$. So it is an admissible uncertainty set for Theorem 13.3.1.
--   2. For every continuation value $v=(v_g,v_b)\in\mathbb R^2$, the worst-case expected continuation value is attained and equals
--   $$
--   \max_{(p,1-p)\in\mathcal S}\big(p\,v_g+(1-p)\,v_b\big)=p^n v_g+(1-p^n)v_b+\delta\,|v_g-v_b| .
--   $$
--
--   So for this uncertainty model, each maximization in the robust Bellman recursion (13.3.1) has a closed form. It is the nominal expectation plus a robustness premium $\delta\,|v_g-v_b|$, proportional to the size of the uncertainty interval and to the spread of the continuation values. Nature attains the maximum by moving $p$ to the endpoint $p^n\pm\delta$ that favors the more expensive state.
--
--   **Formalization Note.** States $g,b$ are indices $0,1$ of `Fin 2`. Rows are functions `Fin 2 → ℝ`, and the simplex is Mathlib's `stdSimplex ℝ (Fin 2)`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.3, Example 13.1.1 continued (flying grid), p. 352: weather transition uncertainty box U = {|p_g2g - p^n_g2g| <= delta_g, |p_b2b - p^n_b2b| <= delta_b} with delta <= min[p^n, 1-p^n]; robust recursion (13.3.1), p. 350. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_row_max (pn δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ pn) (hδ2 : δ ≤ 1 - pn)
    (v : Fin 2 → ℝ) :
    let S : Set (Fin 2 → ℝ) := {p | |p 0 - pn| ≤ δ ∧ p 1 = 1 - p 0}
    S.Nonempty ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin 2) ∧
    IsGreatest ((fun p : Fin 2 → ℝ => ∑ j, p j * v j) '' S)
      (pn * v 0 + (1 - pn) * v 1 + δ * |v 0 - v 1|) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
