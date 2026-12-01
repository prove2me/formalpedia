-- Prove2me | Theorems.hex_91.hex_06.Thm_NotCongruentOne_Sol_x_ne_zero
-- name    : NotCongruentOne.Sol.x_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:10.597121+00:00
-- url     : https://prove2.me/theorems/9106cab7-0eaf-5b89-9ee2-44b495dc3109
-- title:
--   Sol: x ne zero
-- statement:
--   The Sol construction uses the x ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L28-L33
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L28-L33

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.Sol.x_ne_zero {x y z : ℤ} (h : Sol x y z) : x ≠ 0 := by sorry
