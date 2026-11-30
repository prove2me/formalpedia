-- Prove2me | Theorems.hex_79.hex_d3.Thm_SumsDifferences_CoupledEntropy_support_margSnd_subset
-- name    : SumsDifferences.CoupledEntropy.support_margSnd_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:36.202261+00:00
-- url     : https://prove2.me/theorems/79d38250-97de-47ba-aa11-f8f1241453a6
-- title:
--   Coupled Entropy: support marg Snd subset
-- statement:
--   The Coupled Entropy construction uses the support marg Snd subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L403-L408
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L403-L408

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

theorem SumsDifferences.CoupledEntropy.support_margSnd_subset {Γ : Finset (G × G)} {X Y : Finset G} (h : Γ ⊆ X ×ˢ Y) :
    (margSnd Γ).coeff.support ⊆ Y := by sorry
