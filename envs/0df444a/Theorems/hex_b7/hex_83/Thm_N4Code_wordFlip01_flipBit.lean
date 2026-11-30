-- Prove2me | Theorems.hex_b7.hex_83.Thm_N4Code_wordFlip01_flipBit
-- name    : N4Code.wordFlip01_flipBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:08.606818+00:00
-- url     : https://prove2.me/theorems/b7835a15-7bea-52d4-afcb-b23120dbc582
-- title:
--   N4 Code: word Flip01 flip Bit
-- statement:
--   `wordFlip01` commutes with flipping the type-1 changed column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1759-L1769
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1759-L1769

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.wordFlip01_flipBit {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    wordFlip01 C (flipBit t y) = flipBit t (wordFlip01 C y) := by sorry
