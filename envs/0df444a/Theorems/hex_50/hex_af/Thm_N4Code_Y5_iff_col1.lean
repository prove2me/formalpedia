-- Prove2me | Theorems.hex_50.hex_af.Thm_N4Code_Y5_iff_col1
-- name    : N4Code.Y5_iff_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:42:25.227389+00:00
-- url     : https://prove2.me/theorems/50af0a2c-de54-461e-a35e-216c8d80cd66
-- title:
--   N4 Code: Y5 iff col1
-- statement:
--   eq. c15: y ∈ Y5 iff y₁ = 1, d₁∧d₂ ≥ d₄+2 and d₃ = d₄+1 (paper §7.1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L124-L190
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L124-L190

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5_iff_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    Y5 C t y ↔ y t = true ∧ min (dRow C 0 y) (dRow C 1 y) ≥ dRow C 3 y + 2 ∧
      dRow C 2 y = dRow C 3 y + 1 := by sorry
