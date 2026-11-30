-- Prove2me | Theorems.hex_d1.hex_1d.Thm_N4Code_linear3_classified
-- name    : N4Code.linear3_classified
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:42.730891+00:00
-- url     : https://prove2.me/theorems/d11d9948-8286-4605-955f-dcf415e33afd
-- title:
--   N4 Code: linear3 classified
-- statement:
--   The N4 Code construction uses the linear3 classified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9894-L10301
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9894-L10301

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear3_classified (D : Code 3) (hlin : IsLinear D) :
    Equivalent CA D ∨ Equivalent (linearCode 1 1 1) D ∨ Equivalent (linearCode 1 2 0) D := by sorry
