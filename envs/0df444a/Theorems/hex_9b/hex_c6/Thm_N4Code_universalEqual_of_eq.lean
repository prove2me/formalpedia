-- Prove2me | Theorems.hex_9b.hex_c6.Thm_N4Code_universalEqual_of_eq
-- name    : N4Code.universalEqual_of_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:06.111355+00:00
-- url     : https://prove2.me/theorems/9bc6d006-e31e-44cd-bc15-415e952813ce
-- title:
--   N4 Code: universal Equal of eq
-- statement:
--   Code equality gives universal equality of performance.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7731-L7733
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7731-L7733

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_of_eq {n : ℕ} {C D : Code n} (h : C = D) : UniversalEqual C D := by sorry
