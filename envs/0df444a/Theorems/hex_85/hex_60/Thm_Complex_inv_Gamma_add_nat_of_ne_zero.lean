-- Prove2me | Theorems.hex_85.hex_60.Thm_Complex_inv_Gamma_add_nat_of_ne_zero
-- name    : Complex.inv_Gamma_add_nat_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:53.567535+00:00
-- url     : https://prove2.me/theorems/85609987-0b06-5dc2-a0f8-cc7c1a08d894
-- title:
--   Complex: inv Gamma add nat of ne zero
-- statement:
--   Reciprocal Gamma after a natural shift, as a product of reciprocals, provided none of the
--   intermediate points is a non-positive integer.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L40-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L40-L61

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Complex

theorem Complex.inv_Gamma_add_nat_of_ne_zero {s : ℂ} {n : ℕ}
    (h : ∀ k < n, s + k ≠ 0) :
    (Gamma (s + n))⁻¹ = (Gamma s)⁻¹ * ∏ k ∈ range n, (s + k)⁻¹ := by sorry
