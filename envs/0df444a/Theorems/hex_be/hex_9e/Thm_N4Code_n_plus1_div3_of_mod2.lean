-- Prove2me | Theorems.hex_be.hex_9e.Thm_N4Code_n_plus1_div3_of_mod2
-- name    : N4Code.n_plus1_div3_of_mod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:17.11079+00:00
-- url     : https://prove2.me/theorems/be9e556f-5c9e-5c25-b7da-5e9a3061e370
-- title:
--   N4 Code: n plus1 div3 of mod2
-- statement:
--   (n+1)/3 = n/3 + 1 when n ≡ 2 mod 3.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L725-L728
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L725-L728

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.n_plus1_div3_of_mod2 {n : ℕ} (h : n % 3 = 2) : (n + 1) / 3 = n / 3 + 1 := by sorry
