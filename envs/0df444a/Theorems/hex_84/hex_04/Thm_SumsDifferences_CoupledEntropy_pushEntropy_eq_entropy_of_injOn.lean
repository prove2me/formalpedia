-- Prove2me | Theorems.hex_84.hex_04.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_entropy_of_injOn
-- name    : SumsDifferences.CoupledEntropy.pushEntropy_eq_entropy_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:59.247385+00:00
-- url     : https://prove2.me/theorems/8404593e-f222-46be-a36a-f95bfef4c0b2
-- title:
--   Coupled Entropy: push Entropy eq entropy of inj On
-- statement:
--   The entropy of an injective random variable is the entropy of the law.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L62-L73
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L62-L73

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
variable {ι ι' α : Type*}

theorem SumsDifferences.CoupledEntropy.pushEntropy_eq_entropy_of_injOn [DecidableEq α] {Ω : Finset ι} {p : ι → ℝ}
    {F : ι → α} (hF : Set.InjOn F Ω) : pushEntropy Ω p F = entropy Ω p := by sorry
