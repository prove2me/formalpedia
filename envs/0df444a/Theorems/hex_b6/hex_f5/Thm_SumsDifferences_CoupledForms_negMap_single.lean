-- Prove2me | Theorems.hex_b6.hex_f5.Thm_SumsDifferences_CoupledForms_negMap_single
-- name    : SumsDifferences.CoupledForms.negMap_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:54.774526+00:00
-- url     : https://prove2.me/theorems/b6f54a5e-4f82-4cf4-bf9b-353390297c00
-- title:
--   Coupled Forms: neg Map single
-- statement:
--   The Coupled Forms construction uses the neg Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L61-L64
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L61-L64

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

theorem SumsDifferences.CoupledForms.negMap_single (a : G) (r : ℝ) :
    negMap (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (-a) r := by sorry
