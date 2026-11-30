-- Prove2me | Theorems.hex_c2.hex_ce.Thm_SumsDifferences_MultiScale_sub_sub_eq
-- name    : SumsDifferences.MultiScale.sub_sub_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:55.048869+00:00
-- url     : https://prove2.me/theorems/c2ce4931-843c-44f6-b15a-e85e72cc75c3
-- title:
--   Multi Scale: sub sub eq
-- statement:
--   The Multi Scale construction uses the sub sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L39-L42
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L39-L42

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem SumsDifferences.MultiScale.sub_sub_eq (B : Finset G) (h : ℕ) :
    (h • B - h • B) - (h • B - h • B) - B = (2 * h) • B - (2 * h + 1) • B := by sorry
