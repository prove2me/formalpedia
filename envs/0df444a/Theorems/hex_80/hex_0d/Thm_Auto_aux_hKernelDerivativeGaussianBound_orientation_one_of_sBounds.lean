-- Prove2me | Theorems.hex_80.hex_0d.Thm_Auto_aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds
-- name    : Auto.aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:50:03.608621+00:00
-- url     : https://prove2.me/theorems/800d8616-8b8d-5945-a631-5b12f2aaf9b1
-- title:
--   Auto: aux h Kernel Derivative Gaussian Bound orientation one of s Bounds
-- statement:
--   This auxiliary theorem carries out the differentiated six-term kernel algebra in the
--   nontrivial-orientation case.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2167-L2349
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2167-L2349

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

theorem Auto.aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (horientation : γ.orientation i ≠ 0)
    (hs : ∀ (j : ℤ) (x : ℝ), |sMultiplier γ i j x| ≤
      2 * C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
          scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x))
    (hds : ∀ (j : ℤ) (x : ℝ), |deriv (sMultiplier γ i j) x| ≤
      C_derivativeDiagonalSquareRoot 2 *
        ((aux_hKernelShiftedScale γ i 0 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 0 1 j) x +
          (aux_hKernelShiftedScale γ i 1 1 j)⁻¹ *
            scaledBracketBump 2 (aux_hKernelShiftedScale γ i 1 1 j) x)) :
    aux_HKernelDerivativeGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by sorry
