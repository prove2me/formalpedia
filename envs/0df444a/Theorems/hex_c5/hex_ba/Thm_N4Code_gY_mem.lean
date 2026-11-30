-- Prove2me | Theorems.hex_c5.hex_ba.Thm_N4Code_gY_mem
-- name    : N4Code.gY_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:17:05.901817+00:00
-- url     : https://prove2.me/theorems/c5ba3a8f-fc7c-56a2-b3ae-553ed196bf6c
-- title:
--   N4 Code: g Y mem
-- statement:
--   Exhaustiveness: every word lies in one of the five zones.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L644-L658
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L644-L658

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.gY_mem {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    gY1 dO dP t y ∨ gY2 dO dP t y ∨ gY3 dO dP t y ∨ gY4 dO dP t y ∨
      gY5 dO dP t y := by sorry
