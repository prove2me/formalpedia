-- Prove2me | Theorems.hex_5e.hex_1e.Thm_ExoticMean_translate_mem_vanishing
-- name    : ExoticMean.translate_mem_vanishing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:44.553942+00:00
-- url     : https://prove2.me/theorems/5e1e49c5-09ae-51ab-8a6d-94d6637393a1
-- title:
--   Exotic Mean: translate mem vanishing
-- statement:
--   The Exotic Mean construction uses the translate mem vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L233-L250
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L233-L250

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

theorem ExoticMean.translate_mem_vanishing (a : ℝ) (f : LinftyPer)
    (hf : f ∈ vanishingOnDenseOpen) : translate a f ∈ vanishingOnDenseOpen := by sorry
