-- Prove2me | Theorems.hex_9b.hex_f7.Thm_N4Code_Even_add_of_iff
-- name    : N4Code.Even_add_of_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:42:12.580328+00:00
-- url     : https://prove2.me/theorems/9bf7bfd7-4918-4ad3-b7c1-98c99e3af4c6
-- title:
--   N4 Code: Even add of iff
-- statement:
--   Same-parity `a` and `b` have even sum.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1467-L1472
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1467-L1472

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Even_add_of_iff {a b : ℕ} (h : Even a ↔ Even b) : Even (a + b) := by sorry
