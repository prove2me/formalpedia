-- Prove2me | Theorems.hex_90.hex_d5.Thm_N4Code_linCode_ne_equiv_c0form_r0b
-- name    : N4Code.linCode_ne_equiv_c0form_r0b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:05.245716+00:00
-- url     : https://prove2.me/theorems/90d5e608-706e-56ac-bf2a-28cc0dcf694d
-- title:
--   N4 Code: lin Code ne equiv c0form r0b
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd is not equivalent to the
--   canonical optimal code C(k+1,k,k−1) for n = 3k (k ≥ 3).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L554-L565
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L554-L565

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_c0form_r0b {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + 1 + k + (k - 1) = n)
    (hb : Odd b) (hc : Odd c) (hk : 3 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 1) k (k - 1) hsumk) := by sorry
