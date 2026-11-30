-- Prove2me | Theorems.hex_58.hex_d3.Thm_N4Code_dRow_ij_sum_parity
-- name    : N4Code.dRow_ij_sum_parity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:17.648195+00:00
-- url     : https://prove2.me/theorems/58d38931-b4cf-49b8-8458-d66368505876
-- title:
--   N4 Code: d Row ij sum parity
-- statement:
--   d_i + d_j has the parity of w(c_i ⊕ c_j) for any two rows i,j
--   (paper eq. d_i+d_j = w(c_i⊕c_j) + 2K).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L334-L352
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L334-L352

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow_ij_sum_parity {n : ℕ} (C : Code n) (i j : Fin 4) (y : Word n) :
    Even (dRow C i y + dRow C j y) ↔ Even (hammingDist (row C i) (row C j)) := by sorry
