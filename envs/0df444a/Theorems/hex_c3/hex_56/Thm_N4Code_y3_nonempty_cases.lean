-- Prove2me | Theorems.hex_c3.hex_56.Thm_N4Code_y3_nonempty_cases
-- name    : N4Code.y3_nonempty_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:13.54099+00:00
-- url     : https://prove2.me/theorems/c3569342-99de-54fc-9639-59e3429e6f9e
-- title:
--   N4 Code: y3 nonempty cases
-- statement:
--   The N4 Code construction uses the y3 nonempty cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1123-L1297
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L1123-L1297

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.y3_nonempty_cases {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (heven : Even (hammingDist (row2 C) (row3 C)))
    (hcase :
      (Even (count C 2) ∧ Even (count C 3) ∧ Even (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Odd (count C 3) ∧ Odd (count C 6) ∧ Odd (count C 7)) ∨
      (Odd (count C 2) ∧ Odd (count C 3) ∧ Even (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Even (count C 3) ∧ Odd (count C 6) ∧ Even (count C 7)) ∨
      (Odd (count C 2) ∧ Even (count C 3) ∧ Even (count C 6) ∧ Odd (count C 7)) ∨
      (Even (count C 2) ∧ Odd (count C 3) ∧ Even (count C 6) ∧ Odd (count C 7)) ∨
      (Even (count C 2) ∧ Even (count C 3) ∧ Odd (count C 6) ∧ Odd (count C 7))) :
    ∃ y : Word n, Y3 C t y := by sorry
