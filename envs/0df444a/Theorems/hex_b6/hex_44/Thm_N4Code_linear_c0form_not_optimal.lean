-- Prove2me | Theorems.hex_b6.hex_44.Thm_N4Code_linear_c0form_not_optimal
-- name    : N4Code.linear_c0form_not_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:47.27987+00:00
-- url     : https://prove2.me/theorems/b644d25e-eabc-4c61-904b-d73a82168743
-- title:
--   N4 Code: linear c0form not optimal
-- statement:
--   The C0-form linear code (1, b, c) with b,c odd and n odd > 3 is strictly
--   dominated by the canonical optimal linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L882-L982
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L882-L982

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_c0form_not_optimal {n : ℕ} (hn : 3 < n) (hodd : Odd n) {b c : ℕ}
    (hsum : 1 + b + c = n) (hb : Odd b) (hc : Odd c) :
    ∃ O : Code n, IsLinear O ∧ UniversalStrictBetter O (linCode 1 b c hsum) := by sorry
