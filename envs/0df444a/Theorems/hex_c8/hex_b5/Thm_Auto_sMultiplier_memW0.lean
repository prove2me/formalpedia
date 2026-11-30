-- Prove2me | Theorems.hex_c8.hex_b5.Thm_Auto_sMultiplier_memW0
-- name    : Auto.sMultiplier_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:08:51.31171+00:00
-- url     : https://prove2.me/theorems/c8b580ca-c4c3-5fdf-997c-143eb9ca0352
-- title:
--   Auto: s Multiplier mem W0
-- statement:
--   Blueprint label `square root Gaussian difference W0`.
--
--   See also `Auto.squareRootGaussianDifference_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L211-L217
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L211-L217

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

theorem Auto.sMultiplier_memW0 {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    MemW0 (sMultiplier γ i j) := by sorry
