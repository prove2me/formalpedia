-- Prove2me | Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd
-- name    : SumsDifferences.CoupledEntropy.pushWeight_snd_eq_margSnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:04:03.008039+00:00
-- url     : https://prove2.me/theorems/6ead2174-a0a4-4778-9e14-25aaa60a1aa1
-- title:
--   Coupled Entropy: push Weight snd eq marg Snd
-- statement:
--   The Coupled Entropy construction uses the push Weight snd eq marg Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L373-L377
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropySumsetCalculus.lean#L373-L377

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

theorem SumsDifferences.CoupledEntropy.pushWeight_snd_eq_margSnd (Γ : Finset (G × G)) (z : G) :
    pushWeight Γ (fun _ => (#Γ : ℝ)⁻¹) Prod.snd z = (margSnd Γ).coeff z := by sorry
