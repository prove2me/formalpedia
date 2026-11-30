-- Prove2me | Theorems.hex_60.hex_e6.Thm_SumsDifferences_GridClosedForm_inv_step
-- name    : SumsDifferences.GridClosedForm.inv_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:02.616573+00:00
-- url     : https://prove2.me/theorems/60e69fd0-0413-49c7-9ebc-302c28f4ae80
-- title:
--   Grid Closed Form: inv step
-- statement:
--   Inductive step of Lemma 6.4: add the link at `(0, m+3)` and the row inequality of row `m+3`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L244-L269
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L244-L269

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
include hsym hcx hlk

theorem SumsDifferences.GridClosedForm.inv_step (m : ℕ)
    (hI : (Nin - Z (m + 2)) * L ≤ Lam * S + (Z (m + 1) - Z (m + 2)) * h 0 (m + 3)
      - Z (m + 1) * h (m + 2) (m + 3)) :
    (Nin - Z (m + 3)) * L ≤ Lam * S + (Z (m + 2) - Z (m + 3)) * h 0 (m + 4)
      - Z (m + 2) * h (m + 3) (m + 4) := by sorry
