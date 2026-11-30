-- Prove2me | Theorems.hex_4f.hex_94.Thm_SumsDifferences_CoupledForms_negMap_apply_neg
-- name    : SumsDifferences.CoupledForms.negMap_apply_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:58.972047+00:00
-- url     : https://prove2.me/theorems/4f94fa2d-8389-42da-9187-ea5465cc6d58
-- title:
--   Coupled Forms: neg Map apply neg
-- statement:
--   The Coupled Forms construction uses the neg Map apply neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L56-L58
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L56-L58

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
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.negMap_apply_neg (f : AddMonoidAlgebra ℝ G) (y : G) : (negMap f).coeff (-y) = f.coeff y := by sorry
