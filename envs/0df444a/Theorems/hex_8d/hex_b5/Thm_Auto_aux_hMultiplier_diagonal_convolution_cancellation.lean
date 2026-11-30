-- Prove2me | Theorems.hex_8d.hex_b5.Thm_Auto_aux_hMultiplier_diagonal_convolution_cancellation
-- name    : Auto.aux_hMultiplier_diagonal_convolution_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:34:23.447912+00:00
-- url     : https://prove2.me/theorems/8db5f704-0a0b-549b-9c39-00099b3ffb15
-- title:
--   Auto: aux h Multiplier diagonal convolution cancellation
-- statement:
--   Diagonal cancellation rewrites the convolution representative of an N multiplier using a
--   difference of its one-dimensional kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4884-L4956
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4884-L4956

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

theorem Auto.aux_hMultiplier_diagonal_convolution_cancellation
    {n : ℕ} {rho : ℝ → ℝ} (hrho : MemW0 rho) (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (x y c : ℝ) :
    (∫ p : ℝ, hMultiplier γ i j (x + y - p, y - p) * rho p) =
      ∫ q : ℝ, hMultiplier γ i j (x + q, q) * (rho (y - q) - rho c) := by sorry
