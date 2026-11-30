-- Prove2me | Theorems.hex_7f.hex_40.Thm_Auto_lMultiplier_eq_nMultiplier_diagonalConvolution
-- name    : Auto.lMultiplier_eq_nMultiplier_diagonalConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:15:47.136257+00:00
-- url     : https://prove2.me/theorems/7f40db80-9645-575d-a3a2-a63f35b50c83
-- title:
--   Auto: l Multiplier eq n Multiplier diagonal Convolution
-- statement:
--   In an interior coordinate, `L` is the diagonal convolution of `N` and one sigma factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4802-L4835
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4802-L4835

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

theorem Auto.lMultiplier_eq_nMultiplier_diagonalConvolution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hk : γ.k < n - 1) :
    lMultiplier γ ι i j = fun v =>
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) * sigmaMultiplier γ ι i j p := by sorry
