-- Prove2me | Theorems.hex_d0.hex_14.Thm_Auto_aux_twoDimensionalGaussian_le_gaussianBumpProduct
-- name    : Auto.aux_twoDimensionalGaussian_le_gaussianBumpProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:37:57.592723+00:00
-- url     : https://prove2.me/theorems/d014b9af-e740-55ce-a6b9-577d872315e7
-- title:
--   Auto: aux two Dimensional Gaussian le gaussian Bump Product
-- statement:
--   This auxiliary estimate converts the one-dimensional Gaussian bump estimate into the
--   two-dimensional product estimate needed for each Gaussian entry of the kernel multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L712-L734
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L712-L734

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

theorem Auto.aux_twoDimensionalGaussian_le_gaussianBumpProduct (t : Fin 2 → ℝ)
    (ht : ∀ r : Fin 2, 0 < t r) (u : Fin 2) (v : RealPlane) :
    twoDimensionalGaussian t u v ≤ C_gaussianBumpDecay 0 2 ^ 2 *
      (scaledBracketBump 2 (t 0) (W u v).1 *
        scaledBracketBump 2 (t 1) (W u v).2) := by sorry
