-- Prove2me | Theorems.hex_cf.hex_7c.Thm_N4Code_linCode_hDist_13
-- name    : N4Code.linCode_hDist_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:23:40.940638+00:00
-- url     : https://prove2.me/theorems/cf7c562d-5e4b-419d-88f1-bea0253a2331
-- title:
--   N4 Code: lin Code h Dist 13
-- statement:
--   Pairwise row distances of `linCode a b c hsum`: rows 2,4 (d13 = a+c).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L195-L200
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L195-L200

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linCode_hDist_13 {n : ℕ} {a b c : ℕ} (hsum : a + b + c = n) :
    hammingDist (row (linCode a b c hsum) ⟨1, by decide⟩) (row (linCode a b c hsum) ⟨3, by decide⟩) = a + c := by sorry
