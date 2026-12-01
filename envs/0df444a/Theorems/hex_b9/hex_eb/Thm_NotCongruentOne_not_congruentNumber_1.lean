-- Prove2me | Theorems.hex_b9.hex_eb.Thm_NotCongruentOne_not_congruentNumber_1
-- name    : NotCongruentOne.not_congruentNumber_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:38.459967+00:00
-- url     : https://prove2.me/theorems/b9ebc307-6b68-591f-a13b-dd327af1979d
-- title:
--   Not Congruent One: not congruent Number 1
-- statement:
--   **1 is not a congruent number** (Fermat).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L245-L293
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDNotCongruentOne.lean#L245-L293

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
set_option autoImplicit true
open NotCongruentOne

theorem NotCongruentOne.not_congruentNumber_1 : ¬ congruentNumber 1 := by sorry
