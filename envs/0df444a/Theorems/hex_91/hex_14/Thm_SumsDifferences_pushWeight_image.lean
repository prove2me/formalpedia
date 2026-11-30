-- Prove2me | Theorems.hex_91.hex_14.Thm_SumsDifferences_pushWeight_image
-- name    : SumsDifferences.pushWeight_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:07:38.94824+00:00
-- url     : https://prove2.me/theorems/91141317-8570-4373-8e35-d4b0e477e4b5
-- title:
--   Sums Differences: push Weight image
-- statement:
--   If `φ` is injective on `s`, the law `p` on `s.image φ` and the law `p ∘ φ` on `s` give the
--   same pushforward weights.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L38-L45
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L38-L45

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.pushWeight_image {s : Finset ι} {φ : ι → κ} (hinj : Set.InjOn φ s) (p : κ → ℝ)
    (f : κ → α) (a : α) :
    pushWeight (s.image φ) p f a = pushWeight s (fun i => p (φ i)) (fun i => f (φ i)) a := by sorry
