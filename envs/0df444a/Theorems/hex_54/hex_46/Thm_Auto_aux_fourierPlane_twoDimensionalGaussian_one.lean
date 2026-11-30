-- Prove2me | Theorems.hex_54.hex_46.Thm_Auto_aux_fourierPlane_twoDimensionalGaussian_one
-- name    : Auto.aux_fourierPlane_twoDimensionalGaussian_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:09.224314+00:00
-- url     : https://prove2.me/theorems/54462a4c-69ad-585f-b28a-69aa917cfe33
-- title:
--   Auto: aux fourier Plane two Dimensional Gaussian one
-- statement:
--   The rotated two-dimensional Gaussian is evaluated by the measure-preserving $W_1$ change.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1393-L1439
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1393-L1439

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

theorem Auto.aux_fourierPlane_twoDimensionalGaussian_one (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) (ξ η : ℝ) :
    aux_fourierPlane (twoDimensionalGaussian q 1) (ξ, η) =
      (Auto.gaussian (q 0 * ((ξ + η) / Real.sqrt 2)) *
        Auto.gaussian (q 1 * ((-ξ + η) / Real.sqrt 2)) : ℂ) := by sorry
