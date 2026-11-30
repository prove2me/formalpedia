-- Prove2me | Theorems.hex_cd.hex_54.Thm_N4Code_degenerate_to_linear
-- name    : N4Code.degenerate_to_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:44.656025+00:00
-- url     : https://prove2.me/theorems/cd544b1c-0001-57e4-b9e5-080cc86598ab
-- title:
--   N4 Code: degenerate to linear
-- statement:
--   The degenerate corner case of the proof of `thm:two` (Theorem 1): a
--   nonlinear, non-Class-I code with |1|+|3|+|5|+|6| = n and |1| = 0 has all
--   columns of a single type in {3,5,6}; replacing one column by another type in
--   {3,5,6} yields a linear code that is universally better (rows-subset argument
--   via `universalBetter_of_rows_subset` and the `rows_subset_replace_*` lemmas).
--
--   Paper §III-B, Proof of Theorem 1, p. 145, Case 1.  There the |1| > 0 case is
--   handled by `cor:onepo` (Corollary 10), whose proof starts "Since C is
--   nonlinear, we have |1| > 0"; the |1| = 0 case cannot occur for a genuine
--   (n,4) code, as a single positive type among {3,5,6} collapses the four rows to
--   fewer than four distinct codewords.  Since `Code n` does not enforce distinct
--   rows, this degenerate case is handled explicitly here.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3900-L4008
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3900-L4008

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.degenerate_to_linear {n : ℕ} (C : Code n) (hn : 2 ≤ n) (h : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 0) (hnlin : ¬ IsLinear C) :
    ∃ C' : Code n, IsLinear C' ∧ UniversalBetter C' C := by sorry
