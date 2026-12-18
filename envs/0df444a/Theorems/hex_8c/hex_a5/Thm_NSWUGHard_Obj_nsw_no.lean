-- Prove2me | Theorems.hex_8c.hex_a5.Thm_NSWUGHard_Obj_nsw_no
-- name    : NSWUGHard.Obj.nsw_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:17.636532+00:00
-- url     : https://prove2.me/theorems/8ca5bf85-8549-58f1-91cd-a3eaf923e409
-- title:
--   Nash welfare in the NO case of Theorem 4.1
-- statement:
--   If a Problem Instance Family 2 instance with $n$ agents satisfies the NO condition of Theorem 4.1 for $0<\varepsilon\le1/2$, then every allocation has Nash welfare at most
--   $$\Big(\frac1\varepsilon+1+\varepsilon\Big)^{2/3}\Big(3\Big(\frac{65}{81}+3\varepsilon\Big)\Big)^{1/3}n^{-1/3}.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.1, p. 19

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj

/-- NO case of Theorem 1.1: in a Family 2 NO instance (with `ε ≤ 1/2`) every allocation has Nash
welfare at most `(1/ε + 1 + ε)^{2/3} (3(65/81 + 3ε))^{1/3} n^{-1/3}`. -/
theorem nsw_no (ε : ℚ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (I : Family2Instance)
    (h : fam2NoProp ε I) (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) :
    nashWelfare I.inst.realVal X ≤
      (1 / (ε : ℝ) + 1 + ε) ^ ((2 : ℝ) / 3) * (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3) *
        (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) := by sorry

end NSWUGHard.Obj
