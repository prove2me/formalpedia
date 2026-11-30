-- Prove2me | Theorems.hex_9f.hex_03.Thm_N4Code_tableY3_bounds
-- name    : N4Code.tableY3_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:10.558085+00:00
-- url     : https://prove2.me/theorems/9f03f8a7-d45f-50c1-a7ad-6e882314d2f2
-- title:
--   N4 Code: table Y3 bounds
-- statement:
--   Feasibility of a Y₃ table assignment.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1024-L1051
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1024-L1051

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.tableY3_bounds {n : ℕ} (C : Code n) (a1 a2 a3 a4 a5 a6 a7 : ℕ)
    (h1 : a1 ≤ count C 1) (h2 : a2 ≤ count C 2) (h3 : a3 ≤ count C 3)
    (h4 : a4 ≤ count C 4) (h5 : a5 ≤ count C 5) (h6 : a6 ≤ count C 6)
    (h7 : a7 ≤ count C 7) :
    ∀ i ∈ Finset.Icc 0 15, tableY3 a1 a2 a3 a4 a5 a6 a7 i ≤ count C i := by sorry
