-- Prove2me | Theorems.hex_d2.hex_00.Thm_N4Code_linCode_ne_equiv_c0form_r1b
-- name    : N4Code.linCode_ne_equiv_c0form_r1b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:04.221699+00:00
-- url     : https://prove2.me/theorems/d20094b9-123b-40cf-8d32-74b1b9b7892d
-- title:
--   N4 Code: lin Code ne equiv c0form r1b
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd is not equivalent to the
--   canonical optimal code C(k+2,k,k−1) for n = 3k+1 (k ≥ 2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L498-L522
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L498-L522

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_c0form_r1b {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + 2 + k + (k - 1) = n)
    (hb : Odd b) (hc : Odd c) (hk : 2 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 2) k (k - 1) hsumk) := by sorry
