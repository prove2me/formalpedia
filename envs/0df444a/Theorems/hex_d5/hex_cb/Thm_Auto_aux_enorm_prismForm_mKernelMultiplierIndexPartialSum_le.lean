-- Prove2me | Theorems.hex_d5.hex_cb.Thm_Auto_aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le
-- name    : Auto.aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:17.232563+00:00
-- url     : https://prove2.me/theorems/d5cba1b9-2ac8-522d-ae4c-06a460626d7f
-- title:
--   Auto: aux enorm prism Form m Kernel Multiplier Index Partial Sum le
-- statement:
--   The Auto construction uses the aux enorm prism Form m Kernel Multiplier Index Partial Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3295-L3321
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3295-L3321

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

theorem Auto.aux_enorm_prismForm_mKernelMultiplierIndexPartialSum_le {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (mKernelMultiplierIndexPartialSum γ Mι N) (fun i => F i)‖ₑ ≤
      prismMultiplierIndexPartialAbsoluteSum γ Mι F N := by sorry
