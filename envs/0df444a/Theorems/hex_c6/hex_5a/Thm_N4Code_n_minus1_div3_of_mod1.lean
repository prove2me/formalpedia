-- Prove2me | Theorems.hex_c6.hex_5a.Thm_N4Code_n_minus1_div3_of_mod1
-- name    : N4Code.n_minus1_div3_of_mod1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:58:11.455519+00:00
-- url     : https://prove2.me/theorems/c65a0dce-7c63-4e33-8269-abca6eecdb0d
-- title:
--   N4 Code: n minus1 div3 of mod1
-- statement:
--   (n−1)/3 = n/3 when n ≡ 1 mod 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L731-L734
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L731-L734

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n_minus1_div3_of_mod1 {n : ℕ} (h : n % 3 = 1) (_hn1 : 1 ≤ n) : (n - 1) / 3 = n / 3 := by sorry
