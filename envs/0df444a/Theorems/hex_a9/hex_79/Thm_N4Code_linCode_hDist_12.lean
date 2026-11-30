-- Prove2me | Theorems.hex_a9.hex_79.Thm_N4Code_linCode_hDist_12
-- name    : N4Code.linCode_hDist_12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:28.042965+00:00
-- url     : https://prove2.me/theorems/a9794f0c-b077-4eda-a0b7-63106e0fd48d
-- title:
--   N4 Code: lin Code h Dist 12
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 2,3 (d12 = a+b).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L187-L192
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L187-L192

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_12 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨1, by decide⟩) (row (linCode a b c hsum) ⟨2, by decide⟩) = a + b := by sorry
