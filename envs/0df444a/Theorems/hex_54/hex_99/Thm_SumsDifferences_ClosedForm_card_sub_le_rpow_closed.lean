-- Prove2me | Theorems.hex_54.hex_99.Thm_SumsDifferences_ClosedForm_card_sub_le_rpow_closed
-- name    : SumsDifferences.ClosedForm.card_sub_le_rpow_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:26.916203+00:00
-- url     : https://prove2.me/theorems/54993b97-7e01-555b-aea7-e352ee6fd227
-- title:
--   Closed Form: card sub le rpow closed
-- statement:
--   **`|X − Y| ≤ |X + Y|^{λ∞}`** for all finite sets in an abelian group.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L166-L184
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L166-L184

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.ClosedForm
open CoupledEntropy CoupledForms
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.ClosedForm.card_sub_le_rpow_closed (X Y : Finset G) :
    (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lamInf := by sorry
