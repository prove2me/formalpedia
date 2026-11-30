-- Prove2me | Theorems.hex_87.hex_16.Thm_SumsDifferences_GridClosedForm_tau_bound
-- name    : SumsDifferences.GridClosedForm.tau_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:34.571871+00:00
-- url     : https://prove2.me/theorems/871619f4-8ef3-581b-a4e0-afa7eaca87eb
-- title:
--   Grid Closed Form: tau bound
-- statement:
--   The Grid Closed Form construction uses the tau bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L173-L185
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L173-L185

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

theorem SumsDifferences.GridClosedForm.tau_bound (m : ℕ) : tau f (m + 1) ≤ m * ((f 1 - f 0) - (f (m + 2) - f (m + 1))) := by sorry
