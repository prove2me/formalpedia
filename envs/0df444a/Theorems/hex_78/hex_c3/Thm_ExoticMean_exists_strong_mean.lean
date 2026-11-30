-- Prove2me | Theorems.hex_78.hex_c3.Thm_ExoticMean_exists_strong_mean
-- name    : ExoticMean.exists_strong_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:01.853731+00:00
-- url     : https://prove2.me/theorems/78c35ec5-69c7-5ab1-b9c3-d8a3175e4f62
-- title:
--   Exotic Mean: exists strong mean
-- statement:
--   The invariant mean, with the extra property that it vanishes on functions vanishing
--   a.e. on an open dense set (used in Proposition 3.3).
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L301-L314
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L301-L314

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

theorem ExoticMean.exists_strong_mean :
    ∃ m : LinftyPer →L[ℝ] ℝ,
      ‖m‖ ≤ 1 ∧ Positive m.toLinearMap ∧ m one = 1 ∧
      (∀ a f, m (translate a f) = m f) ∧
      ∀ v ∈ vanishingOnDenseOpen, m v = 0 := by sorry
