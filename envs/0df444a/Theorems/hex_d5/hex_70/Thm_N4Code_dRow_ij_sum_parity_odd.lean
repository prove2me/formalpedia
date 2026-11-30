-- Prove2me | Theorems.hex_d5.hex_70.Thm_N4Code_dRow_ij_sum_parity_odd
-- name    : N4Code.dRow_ij_sum_parity_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:16.230465+00:00
-- url     : https://prove2.me/theorems/d570418f-fa90-4858-833a-5a65e15203ab
-- title:
--   N4 Code: d Row ij sum parity odd
-- statement:
--   The odd-parity version of `dRow_ij_sum_parity`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L405-L413
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L405-L413

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow_ij_sum_parity_odd {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    Odd (dRow C i y + dRow C j y) ↔ Odd (hammingDist (row C i) (row C j)) := by sorry
