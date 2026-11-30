-- Prove2me | Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
-- name    : N4Code.colVal_mem_of_totalCounts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:04.897588+00:00
-- url     : https://prove2.me/theorems/4dedcbdf-de1b-4a43-be68-f9cf9f46c798
-- title:
--   N4 Code: col Val mem of total Counts
-- statement:
--   If the counts over a type set S sum to n, every column has its type in S.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L440-L468
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L440-L468

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.colVal_mem_of_totalCounts {n : ℕ} (C : Code n) (S : Finset ℕ)
    (h : totalCounts C S = n) (t : Fin n) : colVal (C t) ∈ S := by sorry
