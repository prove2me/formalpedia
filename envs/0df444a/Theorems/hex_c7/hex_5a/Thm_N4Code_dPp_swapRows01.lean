-- Prove2me | Theorems.hex_c7.hex_5a.Thm_N4Code_dPp_swapRows01
-- name    : N4Code.dPp_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:10.179887+00:00
-- url     : https://prove2.me/theorems/c75a29c8-0c7d-4400-9ea2-8b83bb9370c0
-- title:
--   N4 Code: d Pp swap Rows01
-- statement:
--   d_P' transports through the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1841-L1846
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1841-L1846

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dPp_swapRows01 {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    dPp (swapRows01Code C) t (wordFlip01 C y) = dPp C t y := by sorry
