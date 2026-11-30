-- Prove2me | Theorems.hex_70.hex_f3.Thm_N4Code_linCode_equiv_sorted
-- name    : N4Code.linCode_equiv_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:18:38.847898+00:00
-- url     : https://prove2.me/theorems/70f37f06-0790-5337-926d-88532348d9d0
-- title:
--   N4 Code: lin Code equiv sorted
-- statement:
--   Equivalent `linCode`s have the same maximum and minimum counts.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L414-L433
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L414-L433

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_equiv_sorted {n a b c A B C : ℕ} (hsum1 : a + b + c = n) (hsum2 : A + B + C = n)
    (h : Equivalent (linCode a b c hsum1) (linCode A B C hsum2)) :
    max a (max b c) = max A (max B C) ∧ min a (min b c) = min A (min B C) ∧
      (a + b + c - max a (max b c) - min a (min b c)) =
        (A + B + C - max A (max B C) - min A (min B C)) := by sorry
