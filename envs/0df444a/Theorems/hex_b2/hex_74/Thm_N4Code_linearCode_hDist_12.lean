-- Prove2me | Theorems.hex_b2.hex_74.Thm_N4Code_linearCode_hDist_12
-- name    : N4Code.linearCode_hDist_12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:17.084225+00:00
-- url     : https://prove2.me/theorems/b274f658-6d97-4f0d-b7e9-9d63c935932a
-- title:
--   N4 Code: linear Code h Dist 12
-- statement:
--   Pairwise row distances of `linearCode a b c`: rows 2,3 (d12 = a+b).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L104-L120
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L104-L120

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linearCode_hDist_12 (a b c : ℕ) :
    hammingDist (row (linearCode a b c) ⟨1, by decide⟩) (row (linearCode a b c) ⟨2, by decide⟩) = a + b := by sorry
