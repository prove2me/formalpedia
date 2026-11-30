-- Prove2me | Theorems.hex_a8.hex_f5.Thm_N4Code_dP_swapRows01
-- name    : N4Code.dP_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:09.457771+00:00
-- url     : https://prove2.me/theorems/a8f5c1ca-0453-5abd-924c-7ff3faa1eb8e
-- title:
--   N4 Code: d P swap Rows01
-- statement:
--   d_P transports through the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1823-L1827
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1823-L1827

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dP_swapRows01 {n : ℕ} (C : Code n) (h07 : Columns07 C) (y : Word n) :
    dP (swapRows01Code C) (wordFlip01 C y) = dP C y := by sorry
