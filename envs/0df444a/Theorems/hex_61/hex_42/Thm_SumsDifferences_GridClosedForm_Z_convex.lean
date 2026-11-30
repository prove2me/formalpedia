-- Prove2me | Theorems.hex_61.hex_42.Thm_SumsDifferences_GridClosedForm_Z_convex
-- name    : SumsDifferences.GridClosedForm.Z_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:00.643052+00:00
-- url     : https://prove2.me/theorems/6142be25-3ea0-4aa4-a6c3-d17bf4113ce5
-- title:
--   Grid Closed Form: Z convex
-- statement:
--   The Grid Closed Form construction uses the Z convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L122-L127
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L122-L127

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.Z_convex (k : ℕ) : 2 * Z (k + 1) ≤ Z k + Z (k + 2) := by sorry
