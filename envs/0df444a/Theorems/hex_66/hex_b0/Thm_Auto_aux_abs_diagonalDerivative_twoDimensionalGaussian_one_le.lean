-- Prove2me | Theorems.hex_66.hex_b0.Thm_Auto_aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
-- name    : Auto.aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:20:28.503707+00:00
-- url     : https://prove2.me/theorems/66b09069-9c96-5fda-a5cd-05143208fdac
-- title:
--   Auto: aux abs diagonal Derivative two Dimensional Gaussian one le
-- statement:
--   This auxiliary estimate bounds the diagonal derivative of a product Gaussian in the
--   nontrivial orientation by the weighted bracket product used in the derivative kernel estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L322-L390
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L322-L390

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

theorem Auto.aux_abs_diagonalDerivative_twoDimensionalGaussian_one_le
    (t : Fin 2 → ℝ) (ht : ∀ r : Fin 2, 0 < t r) (v : RealPlane) :
    |aux_diagonalDerivative (twoDimensionalGaussian t 1) v| ≤
      2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 *
        ((t 0)⁻¹ + (t 1)⁻¹) *
          (scaledBracketBump 2 (t 0) (W 1 v).1 *
            scaledBracketBump 2 (t 1) (W 1 v).2) := by sorry
