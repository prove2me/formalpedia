-- Prove2me | Theorems.hex_4d.hex_54.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_worst_case_exists
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_worst_case_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:11.513136+00:00
-- url     : https://prove2.me/theorems/4d54bd19-e7c5-5e84-8699-c09e2700fa00
-- title:
--   Existence of a tilted worst-case distribution in the entropy model
-- statement:
--   Existence of an exponentially tilted worst-case distribution in the entropy uncertainty model.
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, and let $v\in\mathbb R^n$ be a value vector. For $\beta\ge0$ define the tilted distributions and their divergence from $q$:
--   $$
--   p^{\beta}_j=\frac{q_j\,e^{\beta v_j}}{\sum_kq_k\,e^{\beta v_k}},\qquad g(\beta)=D(p^\beta\|q)=\sum_jp^\beta_j\ln\frac{p^\beta_j}{q_j}.
--   $$
--   Let $\rho\ge0$ and $\beta_1\ge0$ with $\rho\le g(\beta_1)$. Then there is $\beta\in[0,\beta_1]$ such that $p^\beta$ is a worst-case distribution for the entropy model of level $\rho$ (Section 13.2(d)):
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ D(p\|q)\le\rho\Big\}=\sum_jp^\beta_jv_j .
--   $$
--
--   The inner maximization of the robust Bellman recursion (13.3.1) for the entropy model thus reduces to a one-dimensional search for the tilting parameter $\beta$. The function $g$ is continuous with $g(0)=0$, and the worst case is the tilted distribution whose divergence equals the uncertainty level. This is the worst-case nature rule (13.3.3) in explicit form.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_worst_case_exists {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ β₁ : ℝ) (hρ : 0 ≤ ρ) (hβ₁ : 0 ≤ β₁)
    (hreach : ρ ≤ ∑ j, (q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) *
      Real.log ((q j * Real.exp (β₁ * v j) / ∑ k, q k * Real.exp (β₁ * v k)) / q j)) :
    ∃ β ∈ Set.Icc 0 β₁,
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ})
        (∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) * v j) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
