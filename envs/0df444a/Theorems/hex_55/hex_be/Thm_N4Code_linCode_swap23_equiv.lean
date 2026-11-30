-- Prove2me | Theorems.hex_55.hex_be.Thm_N4Code_linCode_swap23_equiv
-- name    : N4Code.linCode_swap23_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:42.440594+00:00
-- url     : https://prove2.me/theorems/55be2460-adc6-47a4-85af-ab4ed576e478
-- title:
--   N4 Code: lin Code swap23 equiv
-- statement:
--   swap23 (5↔6) equivalence for `linCode`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7280-L7286
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7280-L7286

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linCode_swap23_equiv {n : ℕ} {a b c : ℕ} (h1 : a + b + c = n) (h2 : a + c + b = n) :
    Equivalent (linCode a b c h1) (linCode a c b h2) := by sorry
