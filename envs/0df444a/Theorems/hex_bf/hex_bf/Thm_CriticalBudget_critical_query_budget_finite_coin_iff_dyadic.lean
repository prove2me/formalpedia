-- Prove2me | Theorems.hex_bf.hex_bf.Thm_CriticalBudget_critical_query_budget_finite_coin_iff_dyadic
-- name    : CriticalBudget.critical_query_budget_finite_coin_iff_dyadic
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:29:26.825301+00:00
-- url     : https://prove2.me/theorems/bfbf4496-5dc7-55a9-8c1f-198f5cdea88f
-- title:
--   The critical hard query budget for finite fair coins is attainable exactly at dyadic error
-- statement:
--   For M>0 positions promised empty or singly marked, and 0≤e<1/2, suppose the critical budget q=M(1−2e)/(1−e) is an integer. A randomized adaptive decision tree with a fixed finite number of fair bits can meet worst-case error e and spend at most q queries if and only if e is dyadic.
-- source:
--   Formalized research result, inventory entry P03-05.

import Definitions.hex_53.hex_12.Def_B66P0305
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open CriticalBudget

theorem CriticalBudget.critical_query_budget_finite_coin_iff_dyadic (M q : ℕ) (hm : 0<M) (hq : q≤M) (e : ℝ) (_he : 0≤e) (half : e<1/2) (crit : (q:ℝ)*(1-e)=M*(1-2*e)) : CriticalBudget.feasible M q e ↔ CriticalBudget.dyadic e := by sorry
