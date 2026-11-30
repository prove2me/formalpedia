-- Prove2me | Theorems.hex_b9.hex_fc.Thm_SumsDifferences_GridClosedForm_B_zero_succ
-- name    : SumsDifferences.GridClosedForm.B_zero_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:03:26.508359+00:00
-- url     : https://prove2.me/theorems/b9fc65ca-20a2-5cdc-90b4-1857d304e488
-- title:
--   Grid Closed Form: B zero succ
-- statement:
--   The Grid Closed Form construction uses the B zero succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L70-L85
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L70-L85

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.B_zero_succ (k : ℕ) : B 0 (k + 1) = (k + 1) * B 0 k - 1 := by sorry
