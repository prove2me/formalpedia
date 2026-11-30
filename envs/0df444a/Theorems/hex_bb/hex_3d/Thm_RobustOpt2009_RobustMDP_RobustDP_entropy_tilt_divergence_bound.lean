-- Prove2me | Theorems.hex_bb.hex_3d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_tilt_divergence_bound
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_tilt_divergence_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:44.216749+00:00
-- url     : https://prove2.me/theorems/bb3d47b7-92a8-433b-bf4e-11915179ed63
-- title:
--   Divergence of tilted distributions is at most $\beta(b-a)$
-- statement:
--   Upper bound on the divergence of the exponentially tilted distributions in the entropy model.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, let $v\in\mathbb R^n$ satisfy $a\le v_j\le b$ for all $j$, and let $\beta\ge0$. With the tilted distribution $p^\beta_j=q_je^{\beta v_j}/\sum_kq_ke^{\beta v_k}$,
--   $$
--   D(p^\beta\|q)=\sum_jp^\beta_j\ln\frac{p^\beta_j}{q_j}\ \le\ \beta\,(b-a).
--   $$
--
--   In the entropy model of Section 13.2(d), the worst case in the inner maximization of the robust recursion (13.3.1) is a tilted distribution $p^\beta$ whose divergence equals the uncertainty level $\rho$. The bound shows that the corresponding tilting parameter satisfies $\beta\ge\rho/(b-a)$, which gives a lower end for a one-dimensional search over $\beta$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model', p. 348; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_tilt_divergence_bound {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (a b β : ℝ) (ha : ∀ j, a ≤ v j) (hb : ∀ j, v j ≤ b)
    (hβ : 0 ≤ β) :
    ∑ j, (q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) *
      Real.log ((q j * Real.exp (β * v j) / ∑ k, q k * Real.exp (β * v k)) / q j) ≤ β * (b - a) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
