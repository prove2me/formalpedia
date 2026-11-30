-- Prove2me | Theorems.hex_81.hex_6e.Thm_Auto_aux_hMultiplier_diagonalDerivative_decomposition
-- name    : Auto.aux_hMultiplier_diagonalDerivative_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:28:04.423135+00:00
-- url     : https://prove2.me/theorems/816ea203-2515-4fe1-8e04-fc7fb1c650ad
-- title:
--   Auto: aux h Multiplier diagonal Derivative decomposition
-- statement:
--   This auxiliary identity expands the diagonal derivative of the H multiplier once its
--   component restrictions to the diagonal line are differentiable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1042-L1071
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1042-L1071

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

theorem Auto.aux_hMultiplier_diagonalDerivative_decomposition
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (hs₀ : DifferentiableAt ℝ (sMultiplier γ i j) v.1)
    (hs₁ : DifferentiableAt ℝ (sMultiplier γ i j) v.2)
    (htensor : DifferentiableAt ℝ (fun t : ℝ =>
      sMultiplier γ i j (v.1 + t) * sMultiplier γ i j (v.2 + t)) 0)
    (hprev : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i (j - 1) (v.1 + t, v.2 + t)) 0)
    (hcurr : DifferentiableAt ℝ (fun t : ℝ =>
      gammaGaussian γ i j (v.1 + t, v.2 + t)) 0) :
    aux_diagonalDerivative (hMultiplier γ i j) v =
      (deriv (sMultiplier γ i j) v.1 * sMultiplier γ i j v.2 +
        sMultiplier γ i j v.1 * deriv (sMultiplier γ i j) v.2) -
      (aux_diagonalDerivative (gammaGaussian γ i (j - 1)) v -
        aux_diagonalDerivative (gammaGaussian γ i j) v) := by sorry
