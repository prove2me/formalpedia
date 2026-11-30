-- Prove2me | Theorems.hex_c5.hex_cf.Thm_N4Code_Y3_iff_col1
-- name    : N4Code.Y3_iff_col1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:41:46.597818+00:00
-- url     : https://prove2.me/theorems/c5cfe792-a84d-580a-ad52-1d0e51e377a1
-- title:
--   N4 Code: Y3 iff col1
-- statement:
--   eq. c13: y ∈ Y3 iff y₁ = 1, d₄ ≥ d₁∧d₂ and d₁∧d₂ = d₃ (paper §7.1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L28-L121
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L28-L121

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y3_iff_col1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) (hcol : C t = col1) :
    Y3 C t y ↔ y t = true ∧ dRow C 3 y ≥ min (dRow C 0 y) (dRow C 1 y) ∧
      dRow C 2 y = min (dRow C 0 y) (dRow C 1 y) := by sorry
