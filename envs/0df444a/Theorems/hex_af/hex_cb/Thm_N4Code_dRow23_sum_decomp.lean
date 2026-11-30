-- Prove2me | Theorems.hex_af.hex_cb.Thm_N4Code_dRow23_sum_decomp
-- name    : N4Code.dRow23_sum_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:12.341612+00:00
-- url     : https://prove2.me/theorems/afcb06e1-d1f8-500a-a9bd-2bae3d66bdc0
-- title:
--   N4 Code: d Row23 sum decomp
-- statement:
--   d₂ + d₃ = w(c₃⊕c₄) + 2·K for some K (paper eq. in the proof of `thm:even` (Theorem 8)).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L277-L302
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L277-L302

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow23_sum_decomp {n : ℕ} (C : Code n) (y : Word n) :
    ∃ K : ℕ, dRow C 2 y + dRow C 3 y =
      hammingDist (row2 C) (row3 C) + 2 * K := by sorry
