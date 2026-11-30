-- Prove2me | Theorems.hex_b7.hex_55.Thm_Auto_aux_continuous_integral_slice_of_addHaar
-- name    : Auto.aux_continuous_integral_slice_of_addHaar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:32.219138+00:00
-- url     : https://prove2.me/theorems/b75510fd-b952-42a8-ae1c-82ecb42ca515
-- title:
--   Auto: aux continuous integral slice of add Haar
-- statement:
--   Auxiliary continuity statement for integration along a coordinate fibre of a finite-dimensional
--   real Haar space.  It supplies the continuity part of the affine fibre-integration step used by
--   the kernel estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L628-L668
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L628-L668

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

theorem Auto.aux_continuous_integral_slice_of_addHaar {E F K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ProperSpace F]
    [MeasureSpace F] [BorelSpace F] [SFinite (volume : Measure F)]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {f : E × F → K} (hf : MemW0 f) :
    Continuous (fun u : E => ∫ v, f (u, v)) := by sorry
