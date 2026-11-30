-- Prove2me | Theorems.hex_4f.hex_c6.Thm_Auto_aux_fourierPlane_sub
-- name    : Auto.aux_fourierPlane_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:15:36.460387+00:00
-- url     : https://prove2.me/theorems/4fc60af6-6611-5d11-8179-f00bdea8c5e6
-- title:
--   Auto: aux fourier Plane sub
-- statement:
--   Raw Fourier integration is linear for the integrable functions used below.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1556-L1593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1556-L1593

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

theorem Auto.aux_fourierPlane_sub (f g : RealPlane → ℝ)
    (hf : Integrable f) (hg : Integrable g) (ξ : RealPlane) :
    aux_fourierPlane (fun v => f v - g v) ξ =
      aux_fourierPlane f ξ - aux_fourierPlane g ξ := by sorry
