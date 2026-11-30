-- Prove2me | Theorems.hex_8c.hex_a6.Thm_N4Code_cast_linCode
-- name    : N4Code.cast_linCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:16:56.242281+00:00
-- url     : https://prove2.me/theorems/8ca686ec-a4f8-494a-9669-43c014437695
-- title:
--   N4 Code: cast lin Code
-- statement:
--   Casting a `linCode` along the blocklength equality agrees with the
--   proof-cast version.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L738-L741
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L738-L741

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.cast_linCode {m n a b c : ℕ} (h1 : m = n) (hsum1 : a + b + c = m) (hsum2 : a + b + c = n) :
    cast (congrArg Code h1) (linCode a b c hsum1) = linCode a b c hsum2 := by sorry
