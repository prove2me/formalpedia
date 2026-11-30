-- Prove2me | Theorems.hex_5f.hex_3b.Thm_ExoticMean_shift_zero
-- name    : ExoticMean.shift_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:31.251377+00:00
-- url     : https://prove2.me/theorems/5f3bf2b7-d6be-5b29-8df6-3b49d3c156c0
-- title:
--   Exotic Mean: shift zero
-- statement:
--   The Exotic Mean construction uses the shift zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L112-L115
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L112-L115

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

theorem ExoticMean.shift_zero (f : Ambient) : shift 0 f = f := by sorry
