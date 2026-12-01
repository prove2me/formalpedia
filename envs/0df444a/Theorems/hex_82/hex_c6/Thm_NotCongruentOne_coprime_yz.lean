-- Prove2me | Theorems.hex_82.hex_c6.Thm_NotCongruentOne_coprime_yz
-- name    : NotCongruentOne.coprime_yz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:47.95672+00:00
-- url     : https://prove2.me/theorems/82c6a7f0-7818-5b4d-b5ee-6a957bba2565
-- title:
--   Not Congruent One: coprime yz
-- statement:
--   In a minimal solution, `y` and `z` are coprime.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L74-L87
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L74-L87

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.coprime_yz {x y z : ℤ} (h : Minimal x y z) : Int.gcd y z = 1 := by sorry
