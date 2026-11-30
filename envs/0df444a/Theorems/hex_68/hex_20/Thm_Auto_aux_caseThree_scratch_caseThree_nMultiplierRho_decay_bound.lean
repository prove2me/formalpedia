-- Prove2me | Theorems.hex_68.hex_20.Thm_Auto_aux_caseThree_scratch_caseThree_nMultiplierRho_decay_bound
-- name    : Auto.aux_caseThree.scratch_caseThree_nMultiplierRho_decay_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:27:03.984142+00:00
-- url     : https://prove2.me/theorems/682079a5-73a8-54d7-9fdb-8a87a2055f97
-- title:
--   aux case Three: scratch case Three n Multiplier Rho decay bound
-- statement:
--   The central-band four-scale representative has the `N = 2` two-scale decay needed
--   for Gaussian domination case 3.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12014-L12083
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12014-L12083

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
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_nMultiplierRho_decay_bound {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 = 0) (x : ℝ) :
    |nMultiplierRho γ hkn ι i j x| ≤
      C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2 *
        (scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2 - 1)) x +
          scaledBracketBump 2 (γ.scales i 1 (j + ι.1.2)) x) := by sorry
