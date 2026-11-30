-- Prove2me | Theorems.hex_bd.hex_07.Thm_N4Code_n3_strict_111
-- name    : N4Code.n3_strict_111
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:13.42854+00:00
-- url     : https://prove2.me/theorems/bd07f5e7-ac93-5a65-bcc2-f478ebaf0a65
-- title:
--   N4 Code: n3 strict 111
-- statement:
--   (1,1,3) strictly dominates (1,1,1) (row-superset with a new row).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L848-L860
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L848-L860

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

theorem N4Code.n3_strict_111 : UniversalStrictBetter code113 code111 := by sorry
