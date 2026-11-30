-- Prove2me | Theorems.hex_51.hex_dc.Thm_Auto_aux_gammaGaussian_fourier_diagonal
-- name    : Auto.aux_gammaGaussian_fourier_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:39:30.873258+00:00
-- url     : https://prove2.me/theorems/51dce24d-d6da-5ce8-a5dc-1d20bcf5745b
-- title:
--   Auto: aux gamma Gaussian fourier diagonal
-- statement:
--   The Fourier transform of a gamma Gaussian on the anti-diagonal.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1473-L1505
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1473-L1505

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_gammaGaussian_fourier_diagonal {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (gammaGaussian γ i j) (ξ, -ξ) =
      if _h : γ.orientation i = 0 then
        (Auto.gaussian
          (Real.sqrt ((γ.scales i 0 j) ^ 2 + (γ.scales i 1 j) ^ 2) * ξ) : ℂ)
      else
        (Auto.gaussian
          (Real.sqrt 2 * γ.scales i 1 j * ξ) : ℂ) := by sorry
