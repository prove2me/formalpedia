-- Prove2me | Theorems.hex_a6.hex_44.Thm_Auto_aux_diagonal_convolution_eq_difference
-- name    : Auto.aux_diagonal_convolution_eq_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:58.233405+00:00
-- url     : https://prove2.me/theorems/a6444d4a-2184-5d87-ba68-98131574b3f9
-- title:
--   Auto: aux diagonal convolution eq difference
-- statement:
--   Diagonal cancellation converts a convolution into a difference of its one-dimensional
--   kernel. This is the pointwise bridge used in the Gaussian-domination cases.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2808-L2831
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2808-L2831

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

theorem Auto.aux_diagonal_convolution_eq_difference
    {F : RealPlane → ℝ} (hF : MemW0 F)
    (hzero : ∀ x : ℝ, (∫ q : ℝ, F (x, q)) = 0)
    {rho : ℝ → ℝ} (x y : ℝ)
    (hA : Integrable (fun q : ℝ => F (x, q) * rho (y - q))) :
    (∫ q : ℝ, F (x, q) * rho (y - q)) =
      ∫ q : ℝ, F (x, q) * (rho (y - q) - rho y) := by sorry
