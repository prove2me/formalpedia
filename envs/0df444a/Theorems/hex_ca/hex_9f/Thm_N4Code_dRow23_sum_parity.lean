-- Prove2me | Theorems.hex_ca.hex_9f.Thm_N4Code_dRow23_sum_parity
-- name    : N4Code.dRow23_sum_parity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:45.453336+00:00
-- url     : https://prove2.me/theorems/ca9f3499-ae18-4a41-b1d2-b1a73e290a4b
-- title:
--   N4 Code: d Row23 sum parity
-- statement:
--   d₂ + d₃ has the parity of w(c₃ ⊕ c₄) (paper eq. before the Y5 argument).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L672-L690
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L672-L690

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow23_sum_parity {n : ℕ} (C : Code n) (y : Word n) :
    Even (dRow C 2 y + dRow C 3 y) ↔ Even (hammingDist (row2 C) (row3 C)) := by sorry
