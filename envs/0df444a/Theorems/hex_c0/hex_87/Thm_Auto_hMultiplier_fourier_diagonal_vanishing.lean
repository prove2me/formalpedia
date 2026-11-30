-- Prove2me | Theorems.hex_c0.hex_87.Thm_Auto_hMultiplier_fourier_diagonal_vanishing
-- name    : Auto.hMultiplier_fourier_diagonal_vanishing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:04.103644+00:00
-- url     : https://prove2.me/theorems/c087f420-f740-4bf2-8d5d-0bd4c0c58ce2
-- title:
--   Auto: h Multiplier fourier diagonal vanishing
-- statement:
--   **Proposition (H vanishing).**
--
--   For $\gamma=(k,u,a)\in \Gamma$, $i\in [k)$, $j\in \mathbb{Z}$, and $\xi\in \mathbb{R}$,
--
--   $$
--       \widehat{(H_{\gamma})_{i,j}}(\xi,-\xi)=0\, .
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1617-L1635
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1617-L1635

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

theorem Auto.hMultiplier_fourier_diagonal_vanishing {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (hMultiplier γ i j) (ξ, -ξ) = 0 := by sorry
