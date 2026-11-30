-- Prove2me | Theorems.hex_92.hex_2b.Thm_Auto_aux_hKernelGaussianBound_orientation_zero_of_sBounds
-- name    : Auto.aux_hKernelGaussianBound_orientation_zero_of_sBounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:07:56.595132+00:00
-- url     : https://prove2.me/theorems/922b733e-0615-58b7-bdea-60ef3375183a
-- title:
--   Auto: aux h Kernel Gaussian Bound orientation zero of s Bounds
-- statement:
--   This auxiliary theorem carries out the `u(i)=0` algebra in the proof of the kernel estimate
--   after the one-dimensional diagonal-square-root estimate has been supplied.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1660-L1779
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1660-L1779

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

theorem Auto.aux_hKernelGaussianBound_orientation_zero_of_sBounds {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (horientation : γ.orientation i = 0)
    (hs : ∀ (j : ℤ) (x : ℝ), |sMultiplier γ i j x| ≤
      2 * C_diagonalSquareRoot 2 *
        (scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x)) :
    aux_HKernelGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by sorry
