-- Prove2me | Theorems.hex_aa.hex_70.Thm_ExoticMean_PeriodicSet_indicator_ae
-- name    : ExoticMean.PeriodicSet.indicator_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:28.815746+00:00
-- url     : https://prove2.me/theorems/aa70e4b8-8894-4074-971e-266c33781984
-- title:
--   Periodic Set: indicator ae
-- statement:
--   The Periodic Set construction uses the indicator ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L339-L341
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/ExoticMean.lean#L339-L341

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

theorem ExoticMean.PeriodicSet.indicator_ae (O : PeriodicSet) :
    ⇑O.indicator.val =ᵐ[volume] O.carrier.indicator (fun _ => (1 : ℝ)) := by sorry
