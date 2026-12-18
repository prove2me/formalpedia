-- Prove2me | Theorems.hex_c9.hex_1b.Thm_NSWUGHard_Obj_nsw_ratio
-- name    : NSWUGHard.Obj.nsw_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:31.223513+00:00
-- url     : https://prove2.me/theorems/c91b13d3-96f0-51b0-8061-43d02b921c0b
-- title:
--   The Nash welfare gap tends to $\sqrt[3]{81/65}$
-- statement:
--   For every $\varepsilon_0>0$ there is a rational $\varepsilon\in(0,1/2]$ with
--   $$\Big(\sqrt[3]{81/65}-\varepsilon_0\Big)\Big(\frac1\varepsilon+1+\varepsilon\Big)^{2/3}\Big(3\Big(\frac{65}{81}+3\varepsilon\Big)\Big)^{1/3}\le\Big(\frac1\varepsilon\Big)^{2/3}\big(3(1-\varepsilon)\big)^{1/3}.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.1, pp. 19–20

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard.Obj

/-- The Nash-welfare gap ratio tends to `∛(81/65)`: for every `ε₀ > 0` some rational
`ε ∈ (0, 1/2]` has `(∛(81/65) − ε₀)·S(ε) ≤ C(ε)`. -/
theorem nsw_ratio (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ((81 / 65 : ℝ) ^ ((1 : ℝ) / 3) - ε₀) *
          ((1 / (ε : ℝ) + 1 + ε) ^ ((2 : ℝ) / 3) * (3 * (65 / 81 + 3 * (ε : ℝ))) ^ ((1 : ℝ) / 3)) ≤
        (1 / (ε : ℝ)) ^ ((2 : ℝ) / 3) * (3 * (1 - (ε : ℝ))) ^ ((1 : ℝ) / 3) := by sorry

end NSWUGHard.Obj
