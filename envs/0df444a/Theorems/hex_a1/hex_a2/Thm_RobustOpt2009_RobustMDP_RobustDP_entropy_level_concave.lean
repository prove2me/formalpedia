-- Prove2me | Theorems.hex_a1.hex_a2.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_level_concave
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_level_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:34.4047+00:00
-- url     : https://prove2.me/theorems/a1a25613-e1dc-57e8-992b-fdcf87e938ce
-- title:
--   Worst-case expectation over the entropy ball is concave in the level $\rho$
-- statement:
--   The worst-case expected cost-to-go over the entropy uncertainty set is a concave function of the uncertainty level.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ be a value vector. For $\rho\ge0$, consider the entropy model of Section 13.2(d) and the corresponding inner maximum of the robust Bellman recursion (13.3.1):
--   $$
--   \varphi(\rho)=\sup\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ D(p\|q)=\sum_jp_j\ln\frac{p_j}{q_j}\le\rho\Big\}.
--   $$
--   Then $\varphi$ is concave on $[0,\infty)$: for $\rho_1,\rho_2\ge0$ and $a,b\ge0$ with $a+b=1$,
--   $$
--   a\,\varphi(\rho_1)+b\,\varphi(\rho_2)\ \le\ \varphi(a\rho_1+b\rho_2).
--   $$
--
--   Together with its monotonicity, concavity says that raising the uncertainty level has diminishing returns for nature: each further unit of $\rho$ increases the worst-case expected cost-to-go by less than the previous one. In particular, small uncertainty levels already account for a disproportionate share of the robustness premium.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model' with uncertainty level rho, p. 348; inner maximization in recursion (13.3.1), p. 349. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_level_concave {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun ρ : ℝ => sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
