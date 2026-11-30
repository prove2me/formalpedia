-- Prove2me | Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
-- name    : Auto.hMultiplier_memDoubleSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:12:52.318173+00:00
-- url     : https://prove2.me/theorems/4abff100-1209-539c-bf44-fd70c6d7f727
-- title:
--   Auto: h Multiplier mem Double Sequence
-- statement:
--   **Proposition.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$. Then $H_{\gamma}\in \mathcal{X}_k$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L240-L247
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L240-L247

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

theorem Auto.hMultiplier_memDoubleSequence {n : ℕ} (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (hMultiplier γ) := by sorry
