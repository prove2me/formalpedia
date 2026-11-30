-- Prove2me | Theorems.hex_72.hex_38.Thm_rotate_inverse
-- name    : rotate_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T23:06:55.685396+00:00
-- url     : https://prove2.me/theorems/72383388-6675-53c8-8faa-d747062b570c
-- title:
--   rotate inverse: rotate inverse
-- statement:
--   The rotate inverse construction uses the rotate inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L207-L215
-- source:
--   https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L207-L215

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
noncomputable section
variable {V : Type*} [Fintype V]
variable (d : ℕ) [NeZero d]
variable (G : SimpleGraph V) (hG : IsRegularOfDegree G d)
attribute [local instance] graphAdjDecidable
attribute [local instance] vertexDecidableEq

theorem rotate_inverse (rho : RotationSystem d V) :
    (rotate d G hG rho).symm = rotate d G hG (inverseRotationSystem d rho) := by sorry
