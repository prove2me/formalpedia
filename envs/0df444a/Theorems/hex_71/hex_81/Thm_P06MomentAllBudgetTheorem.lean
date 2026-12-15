-- Prove2me | Theorems.hex_71.hex_81.Thm_P06MomentAllBudgetTheorem
-- name    : P06MomentAllBudgetTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:15:48.924164+00:00
-- url     : https://prove2.me/theorems/71810715-6ec3-542c-8417-edc4ad7c3323
-- title:
--   Exact all-budget moment optimum in every positive order
-- statement:
--   For each positive integer m and 0 ≤ kappa ≤ 1, the maximum of the m-th moment over real interval-integrable densities on [-1,1] bounded in absolute value by one, with zero moments below m and absolute mass at most 2(1-kappa), is attained and equals 2^(1-m)(1-kappa^2). The same quantity bounds the absolute value of that moment.
-- source:
--   P06 continuous-moment auxiliary model; this result does not assert a general CNF or IPS theorem or research priority.

import Definitions.hex_6e.hex_ca.Def_P06MomentAllBudget

theorem P06MomentAllBudgetTheorem : ∀ m : ℕ, 1 ≤ m → ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → P06AllBudget.Sharp m κ := by sorry
