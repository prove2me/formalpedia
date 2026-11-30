-- Prove2me | Theorems.hex_58.hex_9a.Thm_Auto_aux_translation_difference_bound
-- name    : Auto.aux_translation_difference_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:23:15.174159+00:00
-- url     : https://prove2.me/theorems/589ab979-8d71-5fb9-8db1-2537b5bfcabc
-- title:
--   Auto: aux translation difference bound
-- statement:
--   A uniform translation bound that supplies domination for the outer integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L470-L492
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L470-L492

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

theorem Auto.aux_translation_difference_bound
    {f : RealPlane → ℝ} (hf : MemW0 f) (p : RealPlane) :
    (∫ v : RealPlane, ‖f (v - p) - f v‖) ≤
      2 * ∫ v : RealPlane, ‖f v‖ := by sorry
