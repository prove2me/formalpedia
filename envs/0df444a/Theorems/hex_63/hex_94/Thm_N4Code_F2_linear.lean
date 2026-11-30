-- Prove2me | Theorems.hex_63.hex_94.Thm_N4Code_F2_linear
-- name    : N4Code.F2_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:42.285434+00:00
-- url     : https://prove2.me/theorems/63941688-3a8e-471b-a7eb-d2c6c8937e4e
-- title:
--   N4 Code: F2 linear
-- statement:
--   `F2` is a linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L98-L102
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L98-L102

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.F2_linear : IsLinear F2 := by sorry
