-- Prove2me | Theorems.hex_c3.hex_10.Thm_SumsDifferences_GridClosedForm_inv_base
-- name    : SumsDifferences.GridClosedForm.inv_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:59.202179+00:00
-- url     : https://prove2.me/theorems/c310033d-c4af-4e90-9d65-b1c053ec8119
-- title:
--   Grid Closed Form: inv base
-- statement:
--   Base case of Lemma 6.4 (links at `(0,1)`, `(0,2)`, rows 1 and 2, `h(1,1) ≤ S` and the
--   two-copy inequality).
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L277-L314
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L277-L314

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

theorem SumsDifferences.GridClosedForm.inv_base :
    (Nin - Z 2) * L ≤ Lam * S + (Z 1 - Z 2) * h 0 3 - Z 1 * h 2 3 := by sorry
