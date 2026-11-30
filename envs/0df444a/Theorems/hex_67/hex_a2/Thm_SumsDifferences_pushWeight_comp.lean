-- Prove2me | Theorems.hex_67.hex_a2.Thm_SumsDifferences_pushWeight_comp
-- name    : SumsDifferences.pushWeight_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:15.449801+00:00
-- url     : https://prove2.me/theorems/67a235e1-22ef-482a-9879-217bb997a510
-- title:
--   Sums Differences: push Weight comp
-- statement:
--   The pushforward of a pushforward: `pushWeight` composes.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L33-L51
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L33-L51

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.pushWeight_comp (s : Finset ι) (p : ι → ℝ) (f : ι → α) (ψ : α → γ) (c : γ) :
    pushWeight (s.image f) (pushWeight s p f) ψ c = pushWeight s p (fun i => ψ (f i)) c := by sorry
