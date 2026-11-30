-- Prove2me | Theorems.hex_95.hex_4b.Thm_Auto_nKernelWellDefinedness
-- name    : Auto.nKernelWellDefinedness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:58:37.666177+00:00
-- url     : https://prove2.me/theorems/954b689e-48db-5870-97a1-04efaa26f526
-- title:
--   Auto: n Kernel Well Definedness
-- statement:
--   **Proposition.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$ and assume $k\le n-1$. Then for every $\iota\in\mathcal{I}_{\gamma}$,
--   the double sequence $N_{\gamma,\iota}$ is well-defined and belongs to $\mathcal{X}_k$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3981-L3992
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3981-L3992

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

theorem Auto.nKernelWellDefinedness {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) :
    MemDoubleSequence γ.k (nMultiplier γ hkn ι) := by sorry
