-- Prove2me | Theorems.hex_d2.hex_c6.Thm_SumsDifferences_pushEntropy_unif_eq
-- name    : SumsDifferences.pushEntropy_unif_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:56.40622+00:00
-- url     : https://prove2.me/theorems/d2c6bf23-8aea-52ef-8fb0-4d2b72011669
-- title:
--   Sums Differences: push Entropy unif eq
-- statement:
--   The entropy of a random variable under the uniform law, as an explicit finite sum.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L161-L165
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L161-L165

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

theorem SumsDifferences.pushEntropy_unif_eq {s : Finset ι} (f : ι → α) :
    pushEntropy s (fun _ => (#s : ℝ)⁻¹) f
      = ∑ a ∈ s.image f, Real.negMulLog ((#(s.filter fun i => f i = a) : ℝ) / #s) := by sorry
