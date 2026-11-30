-- Prove2me | Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor
-- name    : Auto.aux_fourierPlane_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:47:06.768137+00:00
-- url     : https://prove2.me/theorems/695dcd27-3a90-5e90-850b-bf6d3cd87439
-- title:
--   Auto: aux fourier Plane tensor
-- statement:
--   The raw plane Fourier transform factors over product functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1126-L1157
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1126-L1157

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourierPlane_tensor (f g : ℝ → ℝ) (ξ η : ℝ) :
    aux_fourierPlane (fun v : RealPlane => f v.1 * g v.2) (ξ, η) =
      aux_fourierReal f ξ * aux_fourierReal g η := by sorry
