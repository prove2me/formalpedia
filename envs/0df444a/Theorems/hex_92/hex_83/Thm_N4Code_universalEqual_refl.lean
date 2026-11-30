-- Prove2me | Theorems.hex_92.hex_83.Thm_N4Code_universalEqual_refl
-- name    : N4Code.universalEqual_refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:18.300054+00:00
-- url     : https://prove2.me/theorems/928387ca-0fb1-5b90-9609-45abf7a274e1
-- title:
--   N4 Code: universal Equal refl
-- statement:
--   Universal equality is reflexive.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7736-L7738
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7736-L7738

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.universalEqual_refl {n : ℕ} (C : Code n) : UniversalEqual C C := by sorry
