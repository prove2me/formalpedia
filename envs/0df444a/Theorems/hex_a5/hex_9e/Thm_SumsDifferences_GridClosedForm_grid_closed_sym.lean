-- Prove2me | Theorems.hex_a5.hex_9e.Thm_SumsDifferences_GridClosedForm_grid_closed_sym
-- name    : SumsDifferences.GridClosedForm.grid_closed_sym
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:00.491056+00:00
-- url     : https://prove2.me/theorems/a59e607d-5397-47d1-b04c-33545e777564
-- title:
--   Grid Closed Form: grid closed sym
-- statement:
--   **Grid lemma, symmetric case** (end of §5.4): `N · L ≤ Λ · S`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L327-L359
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L327-L359

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
include hsym hcx hlk hs hstar

theorem SumsDifferences.GridClosedForm.grid_closed_sym (hmx : ∀ i j, h i j ≤ h (i + 1) j) (hnn : ∀ i j, 0 ≤ h i j) :
    Nin * L ≤ Lam * S := by sorry
