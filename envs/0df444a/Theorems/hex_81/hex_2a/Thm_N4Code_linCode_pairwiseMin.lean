-- Prove2me | Theorems.hex_81.hex_2a.Thm_N4Code_linCode_pairwiseMin
-- name    : N4Code.linCode_pairwiseMin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:43.250946+00:00
-- url     : https://prove2.me/theorems/812ae4c6-147c-4555-9c4a-77cc8bd555c7
-- title:
--   N4 Code: lin Code pairwise Min
-- statement:
--   `pairwiseMin` of `linCode a b c hsum` is n − max(a,b,c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L372-L390
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L372-L390

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_pairwiseMin {n a b c : ℕ} (hsum : a + b + c = n) :
    pairwiseMin (linCode a b c hsum) = n - max a (max b c) := by sorry
