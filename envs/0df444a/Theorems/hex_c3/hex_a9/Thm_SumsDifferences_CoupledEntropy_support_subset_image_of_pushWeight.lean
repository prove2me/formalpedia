-- Prove2me | Theorems.hex_c3.hex_a9.Thm_SumsDifferences_CoupledEntropy_support_subset_image_of_pushWeight
-- name    : SumsDifferences.CoupledEntropy.support_subset_image_of_pushWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:41:55.123771+00:00
-- url     : https://prove2.me/theorems/c3a9b375-dbac-5bf1-8663-e6472134098c
-- title:
--   Coupled Entropy: support subset image of push Weight
-- statement:
--   A law with the same weights as a pushforward is supported in the image.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L133-L140
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L133-L140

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

theorem SumsDifferences.CoupledEntropy.support_subset_image_of_pushWeight {ι : Type*} {Ω : Finset ι} {p : ι → ℝ} {F : ι → G}
    {h : AddMonoidAlgebra ℝ G} (hw : ∀ z, pushWeight Ω p F z = h.coeff z) :
    h.coeff.support ⊆ Ω.image F := by sorry
