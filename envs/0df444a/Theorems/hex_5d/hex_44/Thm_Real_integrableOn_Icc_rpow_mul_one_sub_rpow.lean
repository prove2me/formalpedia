-- Prove2me | Theorems.hex_5d.hex_44.Thm_Real_integrableOn_Icc_rpow_mul_one_sub_rpow
-- name    : Real.integrableOn_Icc_rpow_mul_one_sub_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:03.899518+00:00
-- url     : https://prove2.me/theorems/5d444a4d-61fc-4ce1-bc1d-e6a95dcb914c
-- title:
--   Real: integrable On Icc rpow mul one sub rpow
-- statement:
--   The real Euler beta kernel is integrable on the closed unit interval.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L146-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L146-L149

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

theorem Real.integrableOn_Icc_rpow_mul_one_sub_rpow
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (c - 1)) (Set.Icc 0 1) := by sorry
