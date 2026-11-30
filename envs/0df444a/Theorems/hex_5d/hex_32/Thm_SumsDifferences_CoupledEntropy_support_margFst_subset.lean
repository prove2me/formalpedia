-- Prove2me | Theorems.hex_5d.hex_32.Thm_SumsDifferences_CoupledEntropy_support_margFst_subset
-- name    : SumsDifferences.CoupledEntropy.support_margFst_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:57:50.87741+00:00
-- url     : https://prove2.me/theorems/5d32b7ab-0927-4fe7-a26d-98f5115561b3
-- title:
--   Coupled Entropy: support marg Fst subset
-- statement:
--   The Coupled Entropy construction uses the support marg Fst subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L395-L400
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L395-L400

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

theorem SumsDifferences.CoupledEntropy.support_margFst_subset {Γ : Finset (G × G)} {X Y : Finset G} (h : Γ ⊆ X ×ˢ Y) :
    (margFst Γ).coeff.support ⊆ X := by sorry
