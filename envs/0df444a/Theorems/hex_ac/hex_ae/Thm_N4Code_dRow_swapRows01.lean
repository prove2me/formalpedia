-- Prove2me | Theorems.hex_ac.hex_ae.Thm_N4Code_dRow_swapRows01
-- name    : N4Code.dRow_swapRows01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:04.503738+00:00
-- url     : https://prove2.me/theorems/acae7c4e-f9e4-4c5b-89fd-e67d801a6508
-- title:
--   N4 Code: d Row swap Rows01
-- statement:
--   Row distances transport through the swap-and-flip equivalence.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1772-L1785
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1772-L1785

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow_swapRows01 {n : ℕ} (C : Code n) (_h07 : Columns07 C) (j : Fin 4) (y : Word n) :
    dRow (swapRows01Code C) j (wordFlip01 C y) = dRow C (swap01 j) y := by sorry
