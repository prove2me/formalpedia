-- Prove2me | Theorems.hex_6e.hex_a7.Thm_N4Code_w5Arg_reflect
-- name    : N4Code.w5Arg_reflect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:34.12321+00:00
-- url     : https://prove2.me/theorems/6ea74639-62aa-4775-8199-e899fad847ec
-- title:
--   N4 Code: w5 Arg reflect
-- statement:
--   The |5| factors agree under the reflection `w6 ↦ w3 + (|6|-|3|)/2`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1432-L1464
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1432-L1464

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.w5Arg_reflect {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6) :
    w5Arg C (w3 + (count C 6 - count C 3) / 2) = w5ArgY3 C w3 := by sorry
