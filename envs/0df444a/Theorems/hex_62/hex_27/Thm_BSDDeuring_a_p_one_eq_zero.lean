-- Prove2me | Theorems.hex_62.hex_27.Thm_BSDDeuring_a_p_one_eq_zero
-- name    : BSDDeuring.a_p_one_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:31.703993+00:00
-- url     : https://prove2.me/theorems/622787fc-5040-5efc-9374-b03259d37bd6
-- title:
--   BSDDeuring: a p one eq zero
-- statement:
--   The BSDDeuring construction uses the a p one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L79-L79
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L79-L79

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
set_option autoImplicit true
open BSDDeuring
variable (p : ℕ) [Fact p.Prime]

theorem BSDDeuring.a_p_one_eq_zero (hp : p % 4 = 3) : BSDTwist.a_p 1 p = 0 := by sorry
