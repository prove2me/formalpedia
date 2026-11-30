-- Prove2me | Theorems.hex_71.hex_11.Thm_N4Code_linCode_ne_equiv_c0form_r0a
-- name    : N4Code.linCode_ne_equiv_c0form_r0a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:08.441776+00:00
-- url     : https://prove2.me/theorems/7111d1ea-1877-4c33-a437-fab63d2b64cd
-- title:
--   N4 Code: lin Code ne equiv c0form r0a
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd is not equivalent to the
--   canonical optimal code C(k+1,k+1,k−2) for n = 3k (k ≥ 3).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L526-L550
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L526-L550

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_c0form_r0a {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : (k + 1) + (k + 1) + (k - 2) = n)
    (hb : Odd b) (hc : Odd c) (hk : 3 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 1) (k + 1) (k - 2) hsumk) := by sorry
