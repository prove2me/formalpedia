-- Prove2me | Theorems.hex_a7.hex_4b.Thm_N4Code_equivalent_replace_flip
-- name    : N4Code.equivalent_replace_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:42.074085+00:00
-- url     : https://prove2.me/theorems/a74ba0d0-da27-5b53-b35d-2cc40019c046
-- title:
--   N4 Code: equivalent replace flip
-- statement:
--   Flipping one column is an equivalence (used to turn a type-15 column
--   into a type-0 column).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L281-L292
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L281-L292

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.equivalent_replace_flip {n : ℕ} (C : Code n) (t : Fin n) :
    Equivalent C (replaceColumn C t (flipCol (C t))) := by sorry
