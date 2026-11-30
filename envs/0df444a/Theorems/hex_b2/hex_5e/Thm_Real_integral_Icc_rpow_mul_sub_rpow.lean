-- Prove2me | Theorems.hex_b2.hex_5e.Thm_Real_integral_Icc_rpow_mul_sub_rpow
-- name    : Real.integral_Icc_rpow_mul_sub_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:08.332835+00:00
-- url     : https://prove2.me/theorems/b25ef362-2542-5c10-9b5d-0d60b1b65047
-- title:
--   Real: integral Icc rpow mul sub rpow
-- statement:
--   The scaled real Euler beta integral in set-integral form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L180-L221
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L180-L221

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real

theorem Real.integral_Icc_rpow_mul_sub_rpow
    {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    ∫ t in Set.Icc (0 : ℝ) s, t ^ (a - 1) * (s - t) ^ (c - 1) = s ^ (a + c - 1) * ProbabilityTheory.beta a c := by sorry
