-- Prove2me | Theorems.hex_d6.hex_c0.Thm_SumsDifferences_pushWeight_unif
-- name    : SumsDifferences.pushWeight_unif
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:29:41.367195+00:00
-- url     : https://prove2.me/theorems/d6c004bd-fc08-4751-9978-2da6e2c3a987
-- title:
--   Sums Differences: push Weight unif
-- statement:
--   For a uniform law the pushforward weight of `a` is the size of the fibre over `a`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L154-L157
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L154-L157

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
omit [DecidableEq κ]

theorem SumsDifferences.pushWeight_unif {s : Finset ι} (f : ι → α) (a : α) :
    pushWeight s (fun _ => (#s : ℝ)⁻¹) f a = (#(s.filter fun i => f i = a) : ℝ) / #s := by sorry
