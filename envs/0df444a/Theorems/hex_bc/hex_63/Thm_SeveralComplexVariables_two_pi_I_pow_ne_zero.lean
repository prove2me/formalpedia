-- Prove2me | Theorems.hex_bc.hex_63.Thm_SeveralComplexVariables_two_pi_I_pow_ne_zero
-- name    : SeveralComplexVariables.two_pi_I_pow_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:58.572474+00:00
-- url     : https://prove2.me/theorems/bc63e179-f17d-4b7a-8854-eb660c899260
-- title:
--   Several Complex Variables: two pi I pow ne zero
-- statement:
--   No natural-number power of `2 * π * I` vanishes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L171-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L171-L172

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.two_pi_I_pow_ne_zero (n : ℕ) : ((2 * π * I : ℂ) ^ n) ≠ 0 := by sorry
