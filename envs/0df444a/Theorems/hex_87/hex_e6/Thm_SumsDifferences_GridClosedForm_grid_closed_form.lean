-- Prove2me | Theorems.hex_87.hex_e6.Thm_SumsDifferences_GridClosedForm_grid_closed_form
-- name    : SumsDifferences.GridClosedForm.grid_closed_form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:08.620429+00:00
-- url     : https://prove2.me/theorems/87e61263-74bd-49e9-9db4-43ecc93d6e44
-- title:
--   Grid Closed Form: grid closed form
-- statement:
--   **Grid lemma** (Proposition 6.1).  Let `h : ℕ → ℕ → ℝ` be nonnegative, concave and nondecreasing along
--   each axis, with the links `L + h(i,j) ≤ h(i+1,j) + h(i,j+1)`, `h(1,1) ≤ S`, and the symmetric
--   two-copy inequality `22882 L ≤ 5820 S + 8694 h(1,1) + 11645 (h(1,0)+h(0,1)) + 685 (h(2,0)+h(0,2))`.
--   Then `(21512 e + 3148) L ≤ (37804 e - 13144) S`, i.e. `L ≤ λ∞ S` with
--   `λ∞ = (9451 e - 3286)/(5378 e + 787) ≈ 1.4542774489`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L368-L389
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L368-L389

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.grid_closed_form (h : ℕ → ℕ → ℝ) (L S : ℝ)
    (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
    (hcy : ∀ i j, h i (j + 2) + h i j ≤ 2 * h i (j + 1))
    (hmx : ∀ i j, h i j ≤ h (i + 1) j)
    (hmy : ∀ i j, h i j ≤ h i (j + 1))
    (hnn : ∀ i j, 0 ≤ h i j)
    (hlk : ∀ i j, L + h i j ≤ h (i + 1) j + h i (j + 1))
    (hs : h 1 1 ≤ S)
    (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 11645 * (h 1 0 + h 0 1)
      + 685 * (h 2 0 + h 0 2)) :
    (21512 * exp 1 + 3148) * L ≤ (37804 * exp 1 - 13144) * S := by sorry
