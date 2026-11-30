-- Prove2me | Theorems.hex_9a.hex_ff.Thm_Real_integrableOn_Icc_rpow_mul_sub_rpow
-- name    : Real.integrableOn_Icc_rpow_mul_sub_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:23.039963+00:00
-- url     : https://prove2.me/theorems/9affb62c-7f42-49b4-a22a-ee18bcb52989
-- title:
--   Real: integrable On Icc rpow mul sub rpow
-- statement:
--   The real Beta kernel is integrable on every nonnegative closed interval.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L131-L143
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L131-L143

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

theorem Real.integrableOn_Icc_rpow_mul_sub_rpow
    {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (s - t) ^ (c - 1)) (Set.Icc 0 s) := by sorry
