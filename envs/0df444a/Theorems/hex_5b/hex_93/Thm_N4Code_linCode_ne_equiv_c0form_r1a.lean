-- Prove2me | Theorems.hex_5b.hex_93.Thm_N4Code_linCode_ne_equiv_c0form_r1a
-- name    : N4Code.linCode_ne_equiv_c0form_r1a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:54.811805+00:00
-- url     : https://prove2.me/theorems/5b93ba71-a8ae-4bad-aa4c-192314101e17
-- title:
--   N4 Code: lin Code ne equiv c0form r1a
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd is not equivalent to the
--   canonical optimal code C(k+1,k,k) for n = 3k+1 (k ≥ 2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L483-L494
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L483-L494

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_ne_equiv_c0form_r1a {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + 1 + k + k = n)
    (hb : Odd b) (hc : Odd c) (hk : 2 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 1) k k hsumk) := by sorry
