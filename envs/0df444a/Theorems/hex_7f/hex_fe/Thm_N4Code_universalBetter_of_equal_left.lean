-- Prove2me | Theorems.hex_7f.hex_fe.Thm_N4Code_universalBetter_of_equal_left
-- name    : N4Code.universalBetter_of_equal_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:03.57935+00:00
-- url     : https://prove2.me/theorems/7ffefdb0-82d8-4afb-ab8d-0bf569871198
-- title:
--   N4 Code: universal Better of equal left
-- statement:
--   Universal domination through an equal left-hand side.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2488-L2494
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2488-L2494

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.universalBetter_of_equal_left {n : ℕ} (C₁ C₂ C₃ : Code n)
    (h12 : UniversalEqual C₁ C₂) (h23 : UniversalBetter C₂ C₃) :
    UniversalBetter C₁ C₃ := by sorry
