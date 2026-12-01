-- Prove2me | Theorems.hex_75.hex_e1.Thm_BSDDeuring_sum_quadraticChar_comp_eq_mul_of_odd
-- name    : BSDDeuring.sum_quadraticChar_comp_eq_mul_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:35.291372+00:00
-- url     : https://prove2.me/theorems/75e1a2a9-8cfb-5b30-87ce-be1d586741ce
-- title:
--   BSDDeuring: sum quadratic Char comp eq mul of odd
-- statement:
--   The BSDDeuring construction uses the sum quadratic Char comp eq mul of odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L39-L47
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDDeuring.lean#L39-L47

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring
set_option autoImplicit true
open BSDDeuring
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem BSDDeuring.sum_quadraticChar_comp_eq_mul_of_odd {f : F → F} (hf : Function.Odd f) :
    ∑ x : F, quadraticChar F (f x) = quadraticChar F (-1) * ∑ x : F, quadraticChar F (f x) := by sorry
