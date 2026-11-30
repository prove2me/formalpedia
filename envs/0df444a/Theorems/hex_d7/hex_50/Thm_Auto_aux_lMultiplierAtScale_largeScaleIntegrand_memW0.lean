-- Prove2me | Theorems.hex_d7.hex_50.Thm_Auto_aux_lMultiplierAtScale_largeScaleIntegrand_memW0
-- name    : Auto.aux_lMultiplierAtScale_largeScaleIntegrand_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:33.025295+00:00
-- url     : https://prove2.me/theorems/d750b0ff-bb3c-5658-ac74-c93c3cc05d95
-- title:
--   Auto: aux l Multiplier At Scale large Scale Integrand mem W0
-- statement:
--   The cancellative large-scale integrand remains in `W₀` on three variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2140-L2162
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2140-L2162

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

theorem Auto.aux_lMultiplierAtScale_largeScaleIntegrand_memW0
    {F : RealPlane → ℝ} (hF : MemW0 F) (t : ℝ) (ht : 0 < t) :
    MemW0 (fun z : RealPlane × ℝ =>
      F (z.1.1, z.2) *
        (standardBumpRescale t (z.1.2 - z.2) - standardBumpRescale t z.1.2)) := by sorry
