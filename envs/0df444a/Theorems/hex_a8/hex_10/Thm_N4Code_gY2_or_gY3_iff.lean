-- Prove2me | Theorems.hex_a8.hex_10.Thm_N4Code_gY2_or_gY3_iff
-- name    : N4Code.gY2_or_gY3_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:50.261793+00:00
-- url     : https://prove2.me/theorems/a810e037-e068-5c14-8f80-507491685859
-- title:
--   N4 Code: g Y2 or g Y3 iff
-- statement:
--   Y2 ∪ Y3 = {y : d_O > min(d_P, d_P')}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L530-L570
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L530-L570

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.gY2_or_gY3_iff {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    (gY2 dO dP t y ∨ gY3 dO dP t y) ↔ dO y > min (dP y) (dP (flipBit t y)) := by sorry
