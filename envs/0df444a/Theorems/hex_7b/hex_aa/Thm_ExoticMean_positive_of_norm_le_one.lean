-- Prove2me | Theorems.hex_7b.hex_aa.Thm_ExoticMean_positive_of_norm_le_one
-- name    : ExoticMean.positive_of_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:51.320522+00:00
-- url     : https://prove2.me/theorems/7baa4872-b5d4-55b7-8664-028341791433
-- title:
--   Exotic Mean: positive of norm le one
-- statement:
--   Positivity follows from normalization and the norm bound, with the
--   unscaled argument `‖f‖ 1 - f`; this also handles `f = 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L273-L297
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L273-L297

module
public import Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open ExoticMean
attribute [local instance] ExoticMean._p2m_local_instance_bcec75bb9a_47

theorem ExoticMean.positive_of_norm_le_one (m : LinftyPer →L[ℝ] ℝ)
    (hm : ‖m‖ ≤ 1) (h1 : m one = 1) : Positive m.toLinearMap := by sorry
