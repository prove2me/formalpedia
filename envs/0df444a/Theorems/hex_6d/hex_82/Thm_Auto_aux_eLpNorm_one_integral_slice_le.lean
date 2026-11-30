-- Prove2me | Theorems.hex_6d.hex_82.Thm_Auto_aux_eLpNorm_one_integral_slice_le
-- name    : Auto.aux_eLpNorm_one_integral_slice_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:11.602069+00:00
-- url     : https://prove2.me/theorems/6d8254ae-6b5e-5c49-805c-821da37f8956
-- title:
--   Auto: aux e Lp Norm one integral slice le
-- statement:
--   Auxiliary `L¹` contraction of integration along a product fibre.  This is the
--   triangle-inequality/Fubini part of the `M`-to-`K` estimate and is also reused
--   by the kernel-form bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L720-L735
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L720-L735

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

theorem Auto.aux_eLpNorm_one_integral_slice_le {E F K : Type*}
    [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) (ν : Measure F)
    [SFinite μ] [SFinite ν] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : E × F → K} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm (fun u : E => ∫ v, f (u, v) ∂ν) 1 μ ≤ eLpNorm f 1 (μ.prod ν) := by sorry
