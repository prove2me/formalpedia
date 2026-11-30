-- Prove2me | Theorems.hex_a2.hex_36.Thm_Complex_one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat
-- name    : Complex.one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:33.185683+00:00
-- url     : https://prove2.me/theorems/a236a09d-5088-4ea1-ad35-f97e3e7d3c42
-- title:
--   Complex: one div Gamma eq asc Pochhammer mul one div Gamma add nat
-- statement:
--   The natural-shift recurrence for reciprocal Gamma, valid at every complex argument.  This is
--   the pole-free counterpart of expressing an ascending Pochhammer symbol as a quotient of Gamma
--   functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L28-L36
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L28-L36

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

theorem Complex.one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat (z : ℂ) (n : ℕ) :
    (Gamma z)⁻¹ = (ascPochhammer ℂ n).eval z * (Gamma (z + n))⁻¹ := by sorry
