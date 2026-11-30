-- Prove2me | Theorems.hex_d6.hex_c6.Thm_Auto_aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
-- name    : Auto.aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:01.400482+00:00
-- url     : https://prove2.me/theorems/d6c68950-68c6-539b-aa15-f814e1b9e34a
-- title:
--   Auto: aux l Multiplier eq n Multiplier diagonal Convolution of reconstruction
-- statement:
--   A one-dimensional reconstruction turns directly into its diagonal-convolution form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4783-L4797
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4783-L4797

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

theorem Auto.aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (kappa bump : ℝ → ℝ) (hkappa : MemW0 kappa)
    (hL : lMultiplier γ ι i j v =
      ∫ r : ℝ, hMultiplier γ i j (v.1 - r, v.2 - r) * bump r)
    (hrecon : realConvolution (nMultiplierRho γ hkn ι i j) kappa = bump) :
    lMultiplier γ ι i j v =
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) * kappa p := by sorry
