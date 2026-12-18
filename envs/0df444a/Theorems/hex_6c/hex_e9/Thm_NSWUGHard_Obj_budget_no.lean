-- Prove2me | Theorems.hex_6c.hex_e9.Thm_NSWUGHard_Obj_budget_no
-- name    : NSWUGHard.Obj.budget_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:57:27.74573+00:00
-- url     : https://prove2.me/theorems/6ce915df-aa32-5a18-8225-2b1f268b0933
-- title:
--   Budgeted welfare in the NO case of Theorem 4.1
-- statement:
--   If a Family 2 instance with $n$ agents satisfies the NO condition of Theorem 4.1 for $\varepsilon\in(0,1)$ and every budget is $3(1-\varepsilon)/n$, then every allocation has budgeted welfare at most
--   $$\frac{227}{81}+\varepsilon.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.2, p. 20

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj

/-- NO case of Theorem 1.2: with budgets `3(1−ε)/n`, every allocation of a Family 2 NO instance has
budgeted welfare at most `227/81 + ε`. -/
theorem budget_no (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2NoProp ε I) (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) :
    budgetedWelfare I.inst.realVal (fun _ => 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ)) X ≤
      227 / 81 + ε := by sorry

end NSWUGHard.Obj
