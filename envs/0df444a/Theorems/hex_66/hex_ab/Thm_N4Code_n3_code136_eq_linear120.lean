-- Prove2me | Theorems.hex_66.hex_ab.Thm_N4Code_n3_code136_eq_linear120
-- name    : N4Code.n3_code136_eq_linear120
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:42.00266+00:00
-- url     : https://prove2.me/theorems/66abc025-9c19-4bd1-b5e1-6fd9a06a037a
-- title:
--   N4 Code: n3 code136 eq linear120
-- statement:
--   The five n=3 representatives have equal decoding performance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2266-L2267
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L2266-L2267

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

theorem N4Code.n3_code136_eq_linear120 : UniversalEqual code136 (linearCode 1 2 0) := by sorry
