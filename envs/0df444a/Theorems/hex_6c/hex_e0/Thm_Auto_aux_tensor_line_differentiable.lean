-- Prove2me | Theorems.hex_6c.hex_e0.Thm_Auto_aux_tensor_line_differentiable
-- name    : Auto.aux_tensor_line_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:05:27.201851+00:00
-- url     : https://prove2.me/theorems/6ce00bee-1bf9-5ca2-bb94-80197f156037
-- title:
--   Auto: aux tensor line differentiable
-- statement:
--   This auxiliary supplies differentiability along the diagonal line for a tensor square.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L955-L1000
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L955-L1000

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

theorem Auto.aux_tensor_line_differentiable {f : ℝ → ℝ} {v : RealPlane}
    (hf₀ : DifferentiableAt ℝ f v.1) (hf₁ : DifferentiableAt ℝ f v.2) :
    DifferentiableAt ℝ (fun t : ℝ => f (v.1 + t) * f (v.2 + t)) 0 := by sorry
