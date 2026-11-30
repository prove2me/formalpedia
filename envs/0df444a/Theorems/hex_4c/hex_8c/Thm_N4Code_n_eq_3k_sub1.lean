-- Prove2me | Theorems.hex_4c.hex_8c.Thm_N4Code_n_eq_3k_sub1
-- name    : N4Code.n_eq_3k_sub1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:04.555814+00:00
-- url     : https://prove2.me/theorems/4c8cdd9c-8a89-556c-89cf-833489b4d1c8
-- title:
--   N4 Code: n eq 3k sub1
-- statement:
--   n = 3k−1 when n ≡ 2 mod 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L695-L703
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L695-L703

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n_eq_3k_sub1 {n : ℕ} (h : n % 3 = 2) :
    n = ((n + 1) / 3) + ((n + 1) / 3) + (((n + 1) / 3) - 1) := by sorry
