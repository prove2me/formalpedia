-- Prove2me | Theorems.hex_c5.hex_33.Thm_Auto_aux_gammaGaussian_diagonal_differentiable
-- name    : Auto.aux_gammaGaussian_diagonal_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:06:32.298298+00:00
-- url     : https://prove2.me/theorems/c533ded3-1c80-5434-8135-b1b602118346
-- title:
--   Auto: aux gamma Gaussian diagonal differentiable
-- statement:
--   Each gamma Gaussian is differentiable along every translated diagonal line.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1017-L1036
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1017-L1036

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_gammaGaussian_diagonal_differentiable {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (v : RealPlane) :
    DifferentiableAt ℝ (fun t : ℝ => gammaGaussian γ i j (v.1 + t, v.2 + t)) 0 := by sorry
