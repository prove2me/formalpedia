-- Prove2me | Theorems.hex_79.hex_0a.Thm_N4Code_dCode_flip35
-- name    : N4Code.dCode_flip35
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:26.053616+00:00
-- url     : https://prove2.me/theorems/790ad889-de32-495f-acb6-7544b8202b46
-- title:
--   N4 Code: d Code flip35
-- statement:
--   The N4 Code construction uses the d Code flip35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3761-L3764
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3761-L3764

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.dCode_flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dCode (linearCode n3 n5 n6) (flip35 y) = dCode (linearCode n3 n5 n6) y := by sorry
