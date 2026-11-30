-- Prove2me | Theorems.hex_d1.hex_13.Thm_Auto_aux_diagonalDerivative_product
-- name    : Auto.aux_diagonalDerivative_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:17:50.48767+00:00
-- url     : https://prove2.me/theorems/d1139af9-944b-4e6d-afee-41b99164ce57
-- title:
--   Auto: aux diagonal Derivative product
-- statement:
--   This auxiliary product-rule identity is the two-function version needed for differentiated
--   two-dimensional Gaussians.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L95-L151
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L95-L151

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

theorem Auto.aux_diagonalDerivative_product {f g : ℝ → ℝ} {v : RealPlane}
    (hf : DifferentiableAt ℝ f v.1) (hg : DifferentiableAt ℝ g v.2) :
    aux_diagonalDerivative (fun w : RealPlane => f w.1 * g w.2) v =
      deriv f v.1 * g v.2 + f v.1 * deriv g v.2 := by sorry
