-- Prove2me | Theorems.hex_a3.hex_be.Thm_Auto_aux_caseTwo_scratch_caseTwo_representation_from_parts
-- name    : Auto.aux_caseTwo.scratch_caseTwo_representation_from_parts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:51:04.602133+00:00
-- url     : https://prove2.me/theorems/a3be2cac-6865-5dba-b5e0-509b191fc7fb
-- title:
--   aux case Two: scratch case Two representation from parts
-- statement:
--   Algebraic conversion of the decaying-primitive integration-by-parts identity into the
--   diagonal-derivative representation used by the derivative H package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9422-L9456
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9422-L9456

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
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_caseTwo_representation_from_parts {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (rho : ℝ → ℝ)
    (Ptail : ℝ → ℝ)
    (hparts :
      (∫ p : ℝ, rho p * hMultiplier γ i j (v.1 - p, v.2 - p)) =
        -∫ p : ℝ, Ptail p *
          fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1)
    (hfderiv : ∀ p : ℝ,
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1 =
        -aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hrho : rho = nMultiplierRho γ hkn ι i j) :
    nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      Ptail p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p) := by sorry
