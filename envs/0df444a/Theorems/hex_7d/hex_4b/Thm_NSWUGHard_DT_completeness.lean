-- Prove2me | Theorems.hex_7d.hex_4b.Thm_NSWUGHard_DT_completeness
-- name    : NSWUGHard.DT.completeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:54:39.00799+00:00
-- url     : https://prove2.me/theorems/7d4b0bb7-c02a-58c4-a5e5-aa34ec084971
-- title:
--   Completeness of the dictator test (Theorem 3.4)
-- statement:
--   Let $0<\varepsilon<1$, $R\ge1$, and let $X$ be an allocation of Problem Instance Family 1 in which the $2\cdot3^{R-1}$ large-good recipients are exactly the agents $x$ with $x_i>0$. Then there is an allocation $X'$ with the same large-good recipients in which every other agent $u$ has
--   $$v_u(X'_u)\ge\frac{1-\varepsilon}{3^{R-1}}.$$
--
--   This is the completeness half of the dictator test.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 3.4 (Completeness), pp. 11–12

import Mathlib
import Definitions.hex_33.hex_eb.Def_NSWUGHard_Family1

noncomputable section
open Classical

namespace NSWUGHard.DT

/-- Completeness of the dictator test (Theorem 3.4): for a dictator `f_X(x) = 1{x_i > 0}`, the small
goods can be reallocated (keeping the large goods) so that every agent without a large good gets
utility at least `(1 − ε)/3^{R−1}`. -/
theorem completeness (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
      (largeRecipients X).card = 2 * 3 ^ (R - 1) →
      ∀ i : Fin R, (∀ x, fX X x = if 0 < x i then 1 else 0) →
      ∃ X' : Allocation (Agent1 R) (Good1 R), fX X' = fX X ∧
        ∀ u, u ∉ largeRecipients X →
          (1 - ε) / (3 : ℝ) ^ (R - 1) ≤ bundleValue (fam1Val R ε) X' u := by sorry

end NSWUGHard.DT
