-- Prove2me | Theorems.hex_ac.hex_fd.Thm_NSWUGHard_Obj_nsw_yes
-- name    : NSWUGHard.Obj.nsw_yes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:03.471684+00:00
-- url     : https://prove2.me/theorems/acfd1d47-10e5-5523-bf56-6908a5d60609
-- title:
--   Nash welfare in the YES case of Theorem 4.1
-- statement:
--   If a Problem Instance Family 2 instance with $n$ agents satisfies the YES condition of Theorem 4.1 for $\varepsilon\in(0,1)$, then some allocation has Nash welfare at least
--   $$\Big(\frac1\varepsilon\Big)^{2/3}\big(3(1-\varepsilon)\big)^{1/3}n^{-1/3}.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.1, p. 19

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj

/-- YES case of Theorem 1.1: a Family 2 YES instance has Nash welfare at least
`(1/ε)^{2/3} (3(1−ε))^{1/3} n^{-1/3}`. -/
theorem nsw_yes (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2YesProp ε I) :
    ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      (1 / (ε : ℝ)) ^ ((2 : ℝ) / 3) * (3 * (1 - (ε : ℝ))) ^ ((1 : ℝ) / 3) *
          (I.inst.n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ nashWelfare I.inst.realVal X := by sorry

end NSWUGHard.Obj
