-- Prove2me | Theorems.hex_c1.hex_14.Thm_PrivPrivSPA_frontier_branch_weights
-- name    : PrivPrivSPA.frontier_branch_weights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:57:43.835562+00:00
-- url     : https://prove2.me/theorems/c114cf0a-4743-5ecf-bf92-f70ab2a22be1
-- title:
--   Feasible weights for an interior efficient split
-- statement:
--   Let $q<1$ be the common-profile probability, $c$ the common conditional mean, and $z>0$ the unconditional contribution of single-active profiles. If $0<R<qc+z$, some $0\le p\le q$ satisfies $$ (q-p)c < (1-p)R < (q-p)c+z.$$ If $p>0$ then $R<c$. These inequalities put the price between the loser and winner means in the interval branch.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, pp. 31–32, common and single-active components and price calibration for Theorem 5.1. Adapted construction.

import Mathlib.Tactic

theorem PrivPrivSPA.frontier_branch_weights (q c z R : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 ≤ c)
    (hz : 0 < z) (hR : 0 < R) (hM : R < q*c+z) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ q ∧ p < 1 ∧ (p = 0 ∨ R < c) ∧
      (q-p)*c < (1-p)*R ∧ (1-p)*R < (q-p)*c+z := by sorry
