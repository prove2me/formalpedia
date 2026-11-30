-- Prove2me | Theorems.hex_62.hex_dc.Thm_N4Code_hammingDist_row_cast
-- name    : N4Code.hammingDist_row_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:18:43.082013+00:00
-- url     : https://prove2.me/theorems/62dcbf57-977a-4187-9243-d08716b89f6c
-- title:
--   N4 Code: hamming Dist row cast
-- statement:
--   `hammingDist` between two rows is invariant under the cast bijection on
--   positions (used to move from `linearCode` to the cast form `linCode`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L24-L40
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L24-L40

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.hammingDist_row_cast {m n : ℕ} (h : m = n) (C : Code m) (i j : Fin 4) :
    hammingDist (row (cast (congrArg Code h) C) i) (row (cast (congrArg Code h) C) j) =
      hammingDist (row C i) (row C j) := by sorry
