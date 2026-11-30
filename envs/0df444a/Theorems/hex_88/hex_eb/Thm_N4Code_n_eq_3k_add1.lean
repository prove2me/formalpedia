-- Prove2me | Theorems.hex_88.hex_eb.Thm_N4Code_n_eq_3k_add1
-- name    : N4Code.n_eq_3k_add1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:58:37.902442+00:00
-- url     : https://prove2.me/theorems/88eb0f71-dc4c-4ba8-bd94-b560001db4cb
-- title:
--   N4 Code: n eq 3k add1
-- statement:
--   n = 3k+1 when n ≡ 1 mod 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L714-L722
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L714-L722

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n_eq_3k_add1 {n : ℕ} (h : n % 3 = 1) (_hn1 : 1 ≤ n) :
    n = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := by sorry
