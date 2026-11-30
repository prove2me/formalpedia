-- Prove2me | Theorems.hex_5a.hex_52.Thm_N4Code_count_replace_argmin_1
-- name    : N4Code.count_replace_argmin_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:15.910762+00:00
-- url     : https://prove2.me/theorems/5a52b7ab-eb05-4378-b904-0aab16353ab9
-- title:
--   N4 Code: count replace argmin 1
-- statement:
--   Replacing a type-1 column by the argmin type lowers |1| by one.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1837-L1845
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L1837-L1845

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.count_replace_argmin_1 {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t (argminType C)) 1 = count C 1 - 1 := by sorry
