-- Prove2me | Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast
-- name    : N4Code.equivalent_of_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:37.482412+00:00
-- url     : https://prove2.me/theorems/d16bb426-5e56-4923-9315-f11cf21e9fa9
-- title:
--   N4 Code: equivalent of cast
-- statement:
--   Transporting an equivalence along an equal-length cast.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6515-L6545
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6515-L6545

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.equivalent_of_cast {m n : ℕ} (h : m = n) {C D : Code m} (hCD : Equivalent C D) :
    Equivalent (cast (congrArg Code h) C) (cast (congrArg Code h) D) := by sorry
