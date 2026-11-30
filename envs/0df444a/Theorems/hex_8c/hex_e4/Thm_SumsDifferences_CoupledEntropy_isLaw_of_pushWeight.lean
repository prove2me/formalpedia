-- Prove2me | Theorems.hex_8c.hex_e4.Thm_SumsDifferences_CoupledEntropy_isLaw_of_pushWeight
-- name    : SumsDifferences.CoupledEntropy.isLaw_of_pushWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:06:05.312568+00:00
-- url     : https://prove2.me/theorems/8ce4863e-38a9-5492-8a68-fc9983c23c77
-- title:
--   Coupled Entropy: is Law of push Weight
-- statement:
--   The pushforward of a probability law is a law.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L144-L150
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L144-L150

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
omit [AddCommGroup G]

theorem SumsDifferences.CoupledEntropy.isLaw_of_pushWeight {ι : Type*} {Ω : Finset ι} {p : ι → ℝ} {F : ι → G}
    {h : AddMonoidAlgebra ℝ G} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hsum : ∑ i ∈ Ω, p i = 1)
    (hw : ∀ z, pushWeight Ω p F z = h.coeff z) : IsLaw h := by sorry
