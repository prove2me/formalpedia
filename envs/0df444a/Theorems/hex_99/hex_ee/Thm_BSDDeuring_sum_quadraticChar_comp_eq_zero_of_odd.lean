-- Prove2me | Theorems.hex_99.hex_ee.Thm_BSDDeuring_sum_quadraticChar_comp_eq_zero_of_odd
-- name    : BSDDeuring.sum_quadraticChar_comp_eq_zero_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:35.380524+00:00
-- url     : https://prove2.me/theorems/99eed0d8-3185-53cb-b307-bb5c8182f77d
-- title:
--   BSDDeuring: sum quadratic Char comp eq zero of odd
-- statement:
--   If `−1` is a non-square in a finite field `F`, the quadratic character sum of an
--   **odd** function vanishes: reindexing by `x ↦ −x` pairs each value with its negative.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L51-L55
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L51-L55

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
set_option autoImplicit true
open BSDDeuring
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem BSDDeuring.sum_quadraticChar_comp_eq_zero_of_odd (hF : quadraticChar F (-1) = -1) {f : F → F}
    (hf : Function.Odd f) : ∑ x : F, quadraticChar F (f x) = 0 := by sorry
