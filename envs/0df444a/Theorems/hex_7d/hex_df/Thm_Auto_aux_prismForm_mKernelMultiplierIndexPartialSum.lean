-- Prove2me | Theorems.hex_7d.hex_df.Thm_Auto_aux_prismForm_mKernelMultiplierIndexPartialSum
-- name    : Auto.aux_prismForm_mKernelMultiplierIndexPartialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:58:24.793136+00:00
-- url     : https://prove2.me/theorems/7ddf2d5f-9692-5735-abc5-51fcf8c944e9
-- title:
--   Auto: aux prism Form m Kernel Multiplier Index Partial Sum
-- statement:
--   The Auto construction uses the aux prism Form m Kernel Multiplier Index Partial Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3238-L3263
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3238-L3263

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

theorem Auto.aux_prismForm_mKernelMultiplierIndexPartialSum {n : ℕ} (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (mKernelMultiplierIndexPartialSum γ Mι N) (fun i => F i) =
      prismMultiplierIndexPartialSum γ Mι F N := by sorry
