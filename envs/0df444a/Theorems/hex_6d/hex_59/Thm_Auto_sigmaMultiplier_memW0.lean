-- Prove2me | Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
-- name    : Auto.sigmaMultiplier_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:13:04.12479+00:00
-- url     : https://prove2.me/theorems/6d590573-20ea-55f0-a852-a94af48d78e3
-- title:
--   Auto: sigma Multiplier mem W0
-- statement:
--   The one-dimensional sigma multiplier is a Wiener function.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3468-L3475
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3468-L3475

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

theorem Auto.sigmaMultiplier_memW0 {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    MemW0 (sigmaMultiplier γ ι i j) := by sorry
