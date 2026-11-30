-- Prove2me | Theorems.hex_ae.hex_25.Thm_Auto_aux_integrable_shear_difference
-- name    : Auto.aux_integrable_shear_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:46.587154+00:00
-- url     : https://prove2.me/theorems/ae253a7b-fa58-5c57-9a5f-ea2f86aa0d68
-- title:
--   Auto: aux integrable shear difference
-- statement:
--   Integrability of the shear difference used in `lMultiplierAtScale_tendsto_hMultiplier`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L460-L467
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L460-L467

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

theorem Auto.aux_integrable_shear_difference
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) :
    Integrable (fun z : RealPlane × ℝ =>
      standardBump z.2 * (f (z.1 - z.2 • (t, t)) - f z.1)) := by sorry
