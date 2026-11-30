-- Prove2me | Theorems.hex_8d.hex_fb.Thm_card_exceptionalDeviations_le
-- name    : card_exceptionalDeviations_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T23:03:49.928991+00:00
-- url     : https://prove2.me/theorems/8dfba3d8-5d3c-402e-bc89-15b08f87028c
-- title:
--   card exceptional Deviations le: card exceptional Deviations le
-- statement:
--   The card exceptional Deviations le construction uses the card exceptional Deviations le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L1445-L1463
-- source:
--   https://github.com/benjamin-dozier/birthday-nonbacktracking/blob/7f4be1aae157cadcbb9511bd6b9ee187d60fb662/Solution.lean#L1445-L1463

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

theorem card_exceptionalDeviations_le (start : OrientedEdge G)
    (rho : GoodOmega d G hG start k) :
    (exceptionalDeviations d G hG start rho).card ≤ 4 * d := by sorry
