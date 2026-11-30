-- Prove2me | Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
-- name    : N4Code.lin_dCode_eq_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:55.356349+00:00
-- url     : https://prove2.me/theorems/96775794-521f-56e4-a4f8-408b373c4bb7
-- title:
--   N4 Code: lin d Code eq min
-- statement:
--   d_C(y) = min(d_O(y), d_P(y)) for the linear split.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L849-L852
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L849-L852

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_dCode_eq_min {n : ℕ} (C : Code n) (y : Word n) :
    dCode C y = min (linO C y) (linP C y) := by sorry
