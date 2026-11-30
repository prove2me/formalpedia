-- Prove2me | Theorems.hex_74.hex_1e.Thm_Auto_aux_diagonalDerivative_twoDimensionalGaussian_one
-- name    : Auto.aux_diagonalDerivative_twoDimensionalGaussian_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:19:26.908321+00:00
-- url     : https://prove2.me/theorems/741e06da-98fb-5bd0-9e00-734b6eab3f42
-- title:
--   Auto: aux diagonal Derivative two Dimensional Gaussian one
-- statement:
--   This auxiliary product-rule identity evaluates the diagonal derivative of a two-dimensional
--   Gaussian in the nontrivial orientation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L266-L316
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L266-L316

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

theorem Auto.aux_diagonalDerivative_twoDimensionalGaussian_one
    (t : Fin 2 → ℝ) (v : RealPlane) :
    aux_diagonalDerivative (twoDimensionalGaussian t 1) v =
      Real.sqrt 2 * deriv (gaussianRescale (t 0)) (W 1 v).1 *
        gaussianRescale (t 1) (W 1 v).2 := by sorry
