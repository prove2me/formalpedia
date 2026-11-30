-- Prove2me | Theorems.hex_a0.hex_be.Thm_N4Code_lambda_cast
-- name    : N4Code.lambda_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:48.923706+00:00
-- url     : https://prove2.me/theorems/a0be1916-3c82-5ab7-b03c-306963135c11
-- title:
--   N4 Code: lambda cast
-- statement:
--   A casted code has the same λ as the original (the cast is a bijection on
--   the word space).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6440-L6496
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6440-L6496

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.lambda_cast {m n : ℕ} (h : m = n) (C : Code m) (ε : ℝ) :
    lambda (cast (congrArg Code h) C) ε = lambda C ε := by sorry
