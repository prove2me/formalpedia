-- Prove2me | Theorems.hex_a6.hex_73.Thm_N4Code_linCode_pairwiseMax
-- name    : N4Code.linCode_pairwiseMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:51.241749+00:00
-- url     : https://prove2.me/theorems/a673815f-78f4-5ed2-b677-b04a12ddbb91
-- title:
--   N4 Code: lin Code pairwise Max
-- statement:
--   `pairwiseMax` of `linCode a b c hsum` is n − min(a,b,c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L393-L411
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L393-L411

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_pairwiseMax {n a b c : ℕ} (hsum : a + b + c = n) :
    pairwiseMax (linCode a b c hsum) = n - min a (min b c) := by sorry
