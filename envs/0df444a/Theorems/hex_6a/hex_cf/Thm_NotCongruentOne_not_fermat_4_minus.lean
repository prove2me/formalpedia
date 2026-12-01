-- Prove2me | Theorems.hex_6a.hex_cf.Thm_NotCongruentOne_not_fermat_4_minus
-- name    : NotCongruentOne.not_fermat_4_minus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:50.142899+00:00
-- url     : https://prove2.me/theorems/6acfd914-24b7-56ec-9144-b90299c9e00a
-- title:
--   Not Congruent One: not fermat 4 minus
-- statement:
--   **`x ^ 4 - y ^ 4 = z ^ 2` has no solution with `y` and `z` nonzero.**
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L234-L237
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L234-L237

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.not_fermat_4_minus {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) : x ^ 4 - y ^ 4 ≠ z ^ 2 := by sorry
