-- Prove2me | Theorems.hex_8a.hex_b9.Thm_ExoticMean_PeriodicSet_mean_indicator
-- name    : ExoticMean.PeriodicSet.mean_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:34.633121+00:00
-- url     : https://prove2.me/theorems/8ab9be1a-955a-52a1-bb47-9612cc2f3c50
-- title:
--   Periodic Set: mean indicator
-- statement:
--   The Periodic Set construction uses the mean indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L343-L358
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L343-L358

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
open ExoticMean.PeriodicSet

theorem ExoticMean.PeriodicSet.mean_indicator (m : LinftyPer →L[ℝ] ℝ) (h1 : m one = 1)
    (hV : ∀ v ∈ vanishingOnDenseOpen, m v = 0)
    (O : PeriodicSet) (hOo : IsOpen O.carrier) (hOd : Dense O.carrier) :
    m O.indicator = 1 := by sorry
