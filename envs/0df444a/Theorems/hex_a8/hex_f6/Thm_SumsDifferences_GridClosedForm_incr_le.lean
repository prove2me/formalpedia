-- Prove2me | Theorems.hex_a8.hex_f6.Thm_SumsDifferences_GridClosedForm_incr_le
-- name    : SumsDifferences.GridClosedForm.incr_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:49:28.260562+00:00
-- url     : https://prove2.me/theorems/a8f62f01-c1a2-5898-af58-e229f435fd30
-- title:
--   Grid Closed Form: incr le
-- statement:
--   The Grid Closed Form construction uses the incr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L156-L162
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L156-L162

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf

theorem SumsDifferences.GridClosedForm.incr_le (k m : ℕ) : f (k + m + 1) - f (k + m) ≤ f (k + 1) - f k := by sorry
