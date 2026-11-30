-- Prove2me | Theorems.hex_d7.hex_92.Thm_N4Code_n_eq_3k
-- name    : N4Code.n_eq_3k
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:25:34.571891+00:00
-- url     : https://prove2.me/theorems/d7928a1b-6b23-42b7-a805-575af56fc381
-- title:
--   N4 Code: n eq 3k
-- statement:
--   n = 3k when n ≡ 0 mod 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L706-L711
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L706-L711

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n_eq_3k {n : ℕ} (h : n % 3 = 0) (hn1 : 1 ≤ n) :
    n = n / 3 + 1 + n / 3 + (n / 3 - 1) := by sorry
