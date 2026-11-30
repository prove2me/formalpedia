-- Prove2me | Theorems.hex_8a.hex_df.Thm_Auto_aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal
-- name    : Auto.aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:46:10.040523+00:00
-- url     : https://prove2.me/theorems/8adf009f-f52c-508b-b42e-63a766985a40
-- title:
--   Auto: aux deriv s Multiplier bound orientation zero of diagonal
-- statement:
--   This auxiliary consequence translates a derivative diagonal-square-root estimate to the
--   maximum scales used in the `u(i)=0` part of the derivative kernel estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1409-L1454
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1409-L1454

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

theorem Auto.aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (horientation : γ.orientation i = 0)
    (hdiagonal : ∀ x : ℝ,
      |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
        ((aux_sMultiplierScale γ i (j - 1))⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i (j - 1)) x +
          (aux_sMultiplierScale γ i j)⁻¹ *
            scaledBracketBump 2 (aux_sMultiplierScale γ i j) x)) :
    ∀ x : ℝ, |deriv (sMultiplier γ i j) x| ≤ C_derivativeDiagonalSquareRoot 2 *
      ((aux_hKernelMaxScale γ i 0 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 0 j) x +
        (aux_hKernelMaxScale γ i 1 j)⁻¹ *
          scaledBracketBump 2 (aux_hKernelMaxScale γ i 1 j) x) := by sorry
