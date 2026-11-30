-- Prove2me | Theorems.hex_64.hex_77.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_interval_convex
-- name    : RobustOpt2009.RobustMDP.RobustDP.ellipsoid_interval_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:44.020256+00:00
-- url     : https://prove2.me/theorems/64775432-dd0a-5398-9a06-9e59ff58da50
-- title:
--   Ellipsoidal and interval uncertainty sets are convex
-- statement:
--   The ellipsoidal and interval uncertainty models of Section 13.2 are convex sets.
--
--   Let $q,\underline p,\overline p\in\mathbb R^n$, let $H\succ0$ be a symmetric positive definite $n\times n$ matrix, and let $\rho\in\mathbb R$. Then the following sets are convex:
--
--   1. the **ellipsoidal model** (e):
--   $$
--   \mathcal P(\rho)=\big\{p\in\Delta_n:\ (p-q)^TH(p-q)\le\rho^2\big\};
--   $$
--   2. the **interval model** (b):
--   $$
--   \mathcal P=\Big\{p:\ \underline p\le p\le\overline p,\ \sum_jp_j=1\Big\}.
--   $$
--
--   The tractability discussion of Section 13.3.1 assumes that the uncertainty sets are computationally tractable convex sets. Together with the convexity of the entropy, likelihood and MAP models, this confirms that all the uncertainty models listed in Section 13.2 are convex. Consequently, each inner maximization in the robust Bellman recursion (13.3.1) is a convex program.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty models (b) interval and (e) ellipsoidal, pp. 347-348; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem ellipsoid_interval_convex {n : ℕ} (q lo hi : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) :
    Convex ℝ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2} ∧
    Convex ℝ {p : Fin n → ℝ | (∀ j, lo j ≤ p j ∧ p j ≤ hi j) ∧ ∑ j, p j = 1} := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
