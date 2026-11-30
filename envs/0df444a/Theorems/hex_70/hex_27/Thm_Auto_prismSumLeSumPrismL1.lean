-- Prove2me | Theorems.hex_70.hex_27.Thm_Auto_prismSumLeSumPrismL1
-- name    : Auto.prismSumLeSumPrismL1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:48.87717+00:00
-- url     : https://prove2.me/theorems/7027d192-26f7-5bb3-92fe-58e06343a005
-- title:
--   Auto: prism Sum Le Sum Prism L1
-- statement:
--   **Lemma.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$.
--   If $M=\sum_{\iota\in \mathcal{I}_\gamma} M_\iota$ holds in $L^1$ for $M,M_\iota\in
--   W_0((\mathbb{R}^2)^k)$, then for every $\mathbf{F}\in\mathfrak{F}$,
--
--   $$
--   |\Lambda_k(M)(\mathbf{F})| \le \sup_{N\in\mathbb N}\sum_{\substack{\iota\in
--   \mathcal{I}_\gamma\\|\iota|\le N}} |\Lambda_k(M_\iota)(\mathbf{F})|.
--   $$
--
--   Here the supremum is taken in the extended half-line $[0,\infty]$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3345-L3410
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3345-L3410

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

theorem Auto.prismSumLeSumPrismL1 {n : ℕ} (γ : GeometricParameters n)
    (M : Auto.MKernel γ.k)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hM : MemW0 M) (hMι : ∀ ι, MemW0 (Mι ι))
    (hconverges : Tendsto (fun N : ℕ =>
      eLpNorm (mKernelMultiplierIndexPartialSum γ Mι N - M) 1 volume)
      atTop (nhds 0))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ)
    (hF : F ∈ Auto.normalizedFunctionTuples n) :
    ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n M
        (fun i => F i)‖ₑ ≤
      ⨆ N : ℕ, prismMultiplierIndexPartialAbsoluteSum γ Mι F N := by sorry
