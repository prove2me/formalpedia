-- Prove2me | Theorems.hex_61.hex_db.Thm_N4Code_dOp_swapRows01
-- name    : N4Code.dOp_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:12.411019+00:00
-- url     : https://prove2.me/theorems/61db937f-4f28-5d41-b247-166e6d0db9c7
-- title:
--   N4 Code: d Op swap Rows01
-- statement:
--   d_O' transports through the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1849-L1858
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1849-L1858

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dOp_swapRows01 {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    dOp (swapRows01Code C) t (wordFlip01 C y) = dOp C t y := by sorry
