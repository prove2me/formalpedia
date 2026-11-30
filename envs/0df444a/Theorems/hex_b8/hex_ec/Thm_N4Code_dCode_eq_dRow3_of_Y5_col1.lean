-- Prove2me | Theorems.hex_b8.hex_ec.Thm_N4Code_dCode_eq_dRow3_of_Y5_col1
-- name    : N4Code.dCode_eq_dRow3_of_Y5_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:32.295276+00:00
-- url     : https://prove2.me/theorems/b8ece995-9509-5cf8-b9d9-b01a7ed6122d
-- title:
--   N4 Code: d Code eq d Row3 of Y5 col1
-- statement:
--   On `Y5`, the old-code distance is attained by row 3 (paper §7.1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L211-L229
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L211-L229

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.dCode_eq_dRow3_of_Y5_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y5 C t y) : dCode C y = dRow C 3 y := by sorry
