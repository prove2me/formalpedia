-- Prove2me | Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
-- name    : SumsDifferences.CoupledEntropy.IsLaw.nonneg_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:04:56.028877+00:00
-- url     : https://prove2.me/theorems/cf331731-989a-47c3-b763-78113d47f1d5
-- title:
--   Is Law: nonneg on
-- statement:
--   The Is Law construction uses the nonneg on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L153-L154
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L153-L154

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.IsLaw.nonneg_on {f : AddMonoidAlgebra ℝ G} (hf : IsLaw f) :
    ∀ x ∈ f.coeff.support, 0 ≤ f.coeff x := by sorry
