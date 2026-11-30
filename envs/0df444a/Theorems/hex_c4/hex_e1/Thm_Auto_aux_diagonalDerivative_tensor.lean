-- Prove2me | Theorems.hex_c4.hex_e1.Thm_Auto_aux_diagonalDerivative_tensor
-- name    : Auto.aux_diagonalDerivative_tensor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:01.197761+00:00
-- url     : https://prove2.me/theorems/c4e12fe0-757c-5340-b903-815d394a7d66
-- title:
--   Auto: aux diagonal Derivative tensor
-- statement:
--   This auxiliary product-rule identity evaluates the manuscript's diagonal derivative on a
--   tensor product of two copies of a differentiable one-dimensional function.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L33-L89
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L33-L89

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

theorem Auto.aux_diagonalDerivative_tensor {f : ℝ → ℝ} {v : RealPlane}
    (hf₀ : DifferentiableAt ℝ f v.1) (hf₁ : DifferentiableAt ℝ f v.2) :
    aux_diagonalDerivative (fun w : RealPlane => f w.1 * f w.2) v =
      deriv f v.1 * f v.2 + f v.1 * deriv f v.2 := by sorry
