-- Prove2me | Theorems.hex_b7.hex_12.Thm_SumsDifferences_CoupledForms_ent_negMap
-- name    : SumsDifferences.CoupledForms.ent_negMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:08.468051+00:00
-- url     : https://prove2.me/theorems/b71251e7-ac44-48ec-b5b8-f609f3fab671
-- title:
--   Coupled Forms: ent neg Map
-- statement:
--   The Coupled Forms construction uses the ent neg Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L66-L76
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L66-L76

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

theorem SumsDifferences.CoupledForms.ent_negMap (f : AddMonoidAlgebra ℝ G) : ent (negMap f) = ent f := by sorry
