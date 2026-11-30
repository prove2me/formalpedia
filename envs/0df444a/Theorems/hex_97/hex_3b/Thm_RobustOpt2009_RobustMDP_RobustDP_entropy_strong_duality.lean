-- Prove2me | Theorems.hex_97.hex_3b.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_strong_duality
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_strong_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:40.161749+00:00
-- url     : https://prove2.me/theorems/973bddb1-244f-5a65-b2f8-280f86611598
-- title:
--   Strong duality for the entropy uncertainty model
-- statement:
--   Strong duality, with an attained dual optimum, for the worst-case expectation over the entropy uncertainty model.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, let $v\in\mathbb R^n$, and let $\rho>0$. Write $p^\beta_j=q_je^{\beta v_j}/\sum_kq_ke^{\beta v_k}$ for the tilted distributions. Assume that the level $\rho$ is reachable by tilting, that is, $\rho\le D(p^{\beta_1}\|q)$ for some $\beta_1\ge0$. Define the dual function
--   $$
--   \varphi(\eta)=\eta\rho+\eta\ln\sum_jq_j\,e^{v_j/\eta},\qquad \eta>0 .
--   $$
--   Then there is $\eta^\star>0$ such that
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ D(p\|q)\le\rho\Big\}=\varphi(\eta^\star)=\min_{\eta>0}\varphi(\eta).
--   $$
--
--   The inner maximization of the robust Bellman recursion (13.3.1) over the entropy model of Section 13.2(d) is therefore equivalent to minimizing a convex function of one scalar variable. This is the tractability statement of Section 13.3.1 for this model.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_strong_duality {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ β₁ : ℝ) (hρ : 0 < ρ) (hβ₁ : 0 ≤ β₁)
    (hreach : ρ ≤ ∑ j, (q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) *
      Real.log ((q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) / q j)) :
    ∃ η > 0,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η))) ∧
      ∀ η' > 0, η * ρ + η * Real.log (∑ j, q j * Real.exp (v j / η)) ≤
        η' * ρ + η' * Real.log (∑ j, q j * Real.exp (v j / η')) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
