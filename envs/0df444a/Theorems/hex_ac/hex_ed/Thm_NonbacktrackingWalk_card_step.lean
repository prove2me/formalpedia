-- Prove2me | Theorems.hex_ac.hex_ed.Thm_NonbacktrackingWalk_card_step
-- name    : NonbacktrackingWalk.card_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T23:05:36.43335+00:00
-- url     : https://prove2.me/theorems/acedd47a-cd1d-5628-9b08-37f1378cb342
-- title:
--   Nonbacktracking Walk: card step
-- statement:
--   The Nonbacktracking Walk construction uses the card step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L3721-L3731
-- source:
--   https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L3721-L3731

module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Int.Star
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Definitions.hex_97.hex_d3.Def_BirthdayNonbacktracking_Solution
set_option autoImplicit true
@[expose] public section
public section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
set_option linter.unusedSectionVars false
noncomputable section
variable {V : Type*} [Fintype V]
open NonbacktrackingWalk
variable {G : SimpleGraph V} {start : OrientedEdge G}

theorem NonbacktrackingWalk.card_step {d : ℕ} (hG : IsRegularOfDegree G d) (k : ℕ) :
    Nat.card (NonbacktrackingWalk G start (k + 2)) =
      (d - 1) * Nat.card (NonbacktrackingWalk G start (k + 1)) := by sorry
