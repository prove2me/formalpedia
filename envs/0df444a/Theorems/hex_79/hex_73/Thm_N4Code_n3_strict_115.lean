-- Prove2me | Theorems.hex_79.hex_73.Thm_N4Code_n3_strict_115
-- name    : N4Code.n3_strict_115
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:54.636539+00:00
-- url     : https://prove2.me/theorems/7973f6a5-ef99-4f0e-a26e-a051f3814251
-- title:
--   N4 Code: n3 strict 115
-- statement:
--   The N4 Code construction uses the n3 strict 115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1530-L1531
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1530-L1531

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

theorem N4Code.n3_strict_115 : UniversalStrictBetter code335 code115 := by sorry
