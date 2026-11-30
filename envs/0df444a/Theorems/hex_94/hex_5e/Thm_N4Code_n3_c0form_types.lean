-- Prove2me | Theorems.hex_94.hex_5e.Thm_N4Code_n3_c0form_types
-- name    : N4Code.n3_c0form_types
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:49.352647+00:00
-- url     : https://prove2.me/theorems/945e27a3-a30e-4ca6-87f5-9c35fbb0c8dc
-- title:
--   N4 Code: n3 c0form types
-- statement:
--   Every column of a C0-form `(3,4)` code has type 0, 5, or 6.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L310-L318
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L310-L318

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

theorem N4Code.n3_c0form_types {C0 : Code 3} (h : C0form C0) (t : Fin 3) :
    colVal (C0 t) = 0 ∨ colVal (C0 t) = 5 ∨ colVal (C0 t) = 6 := by sorry
