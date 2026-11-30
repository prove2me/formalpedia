-- Prove2me | Theorems.hex_c4.hex_46.Thm_ExoticMean_one_ae
-- name    : ExoticMean.one_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:41.709521+00:00
-- url     : https://prove2.me/theorems/c446d8d3-a802-5442-b739-d4cd0fb4f41a
-- title:
--   Exotic Mean: one ae
-- statement:
--   The Exotic Mean construction uses the one ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L184-L184
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L184-L184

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

theorem ExoticMean.one_ae : ⇑one.val =ᵐ[volume] fun _ => (1 : ℝ) := by sorry
