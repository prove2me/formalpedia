-- Prove2me | Theorems.hex_a2.hex_91.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_level_concave
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_level_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:54.662238+00:00
-- url     : https://prove2.me/theorems/a2916999-393e-5d37-ac8e-fb090c1ee2a6
-- title:
--   Worst-case expectation over the likelihood set is concave in the level $\rho$
-- statement:
--   The worst-case expected cost-to-go over the likelihood uncertainty set (13.2.1) is a concave function of the uncertainty level.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ be a value vector. For $\rho\ge0$, consider the likelihood model (13.2.1) and the corresponding inner maximum of the robust Bellman recursion (13.3.1):
--   $$
--   \varphi(\rho)=\sup\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ p>0,\ L(p)=\sum_jq_j\ln\frac{q_j}{p_j}\le\rho\Big\}.
--   $$
--   Then $\varphi$ is concave on $[0,\infty)$: for $\rho_1,\rho_2\ge0$ and $a,b\ge0$ with $a+b=1$,
--   $$
--   a\,\varphi(\rho_1)+b\,\varphi(\rho_2)\ \le\ \varphi(a\rho_1+b\rho_2).
--   $$
--
--   As with the entropy model, raising the likelihood uncertainty level has diminishing returns for nature. The worst-case expected cost-to-go grows concavely in $\rho$, so the robustness premium is front-loaded at small uncertainty levels.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model' (13.2.1) with uncertainty level rho, p. 347; inner maximization in recursion (13.3.1), p. 349. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_level_concave {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun ρ : ℝ => sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ})) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
