-- Prove2me | Theorems.hex_9f.hex_e9.Thm_Auto_aux_diagonalDerivative_sub
-- name    : Auto.aux_diagonalDerivative_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:26:47.810135+00:00
-- url     : https://prove2.me/theorems/9fe9bfc8-fc71-444c-82bb-09ebe1947533
-- title:
--   Auto: aux diagonal Derivative sub
-- statement:
--   This auxiliary identity evaluates the diagonal derivative of a difference once both
--   restrictions to the diagonal line are differentiable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L945-L952
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L945-L952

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

theorem Auto.aux_diagonalDerivative_sub
    {f g : RealPlane → ℝ} {v : RealPlane}
    (hf : DifferentiableAt ℝ (fun t : ℝ => f (v.1 + t, v.2 + t)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ => g (v.1 + t, v.2 + t)) 0) :
    aux_diagonalDerivative (fun w : RealPlane => f w - g w) v =
      aux_diagonalDerivative f v - aux_diagonalDerivative g v := by sorry
