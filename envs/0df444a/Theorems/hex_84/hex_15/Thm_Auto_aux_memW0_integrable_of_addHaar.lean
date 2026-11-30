-- Prove2me | Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
-- name    : Auto.aux_memW0_integrable_of_addHaar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:29:00.884763+00:00
-- url     : https://prove2.me/theorems/841563dd-377a-4c43-94e7-54e67fe195d6
-- title:
--   Auto: aux mem W0 integrable of add Haar
-- statement:
--   Auxiliary `L¹` consequence of `MemW0` for arbitrary finite-dimensional Haar spaces.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L541-L548
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L541-L548

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_integrable_of_addHaar {E K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup K] {f : E → K} (hf : MemW0 f) : Integrable f := by sorry
