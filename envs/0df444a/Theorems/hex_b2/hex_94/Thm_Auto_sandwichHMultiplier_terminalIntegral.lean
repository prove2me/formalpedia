-- Prove2me | Theorems.hex_b2.hex_94.Thm_Auto_sandwichHMultiplier_terminalIntegral
-- name    : Auto.sandwichHMultiplier_terminalIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:43:52.039128+00:00
-- url     : https://prove2.me/theorems/b294bf3d-94c4-5362-8692-82e97ac1d1ce
-- title:
--   Auto: sandwich HMultiplier terminal Integral
-- statement:
--   The terminal sandwich built from `H` has zero diagonal integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1839-L1872
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1839-L1872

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

theorem Auto.sandwichHMultiplier_terminalIntegral {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (z : RealVector γ.k) :
    (∫ p : RealVector γ.k,
      sandwichKernel γ (hMultiplier γ) i j (z + p, p)) = 0 := by sorry
