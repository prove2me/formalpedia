-- Prove2me | Theorems.hex_51.hex_2e.Thm_Auto_aux_prismForm_sub
-- name    : Auto.aux_prismForm_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:57:29.233987+00:00
-- url     : https://prove2.me/theorems/512ea101-d54c-5f20-92b5-83af84d3dea7
-- title:
--   Auto: aux prism Form sub
-- statement:
--   The Auto construction uses the aux prism Form sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3279-L3293
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3279-L3293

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

theorem Auto.aux_prismForm_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (M₁ M₂ : Auto.MKernel k)
    (hM₁ : MemW0 M₁) (hM₂ : MemW0 M₂)
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) :
    Auto.prismForm n k hk hkn M₁ (fun i => F i) -
      Auto.prismForm n k hk hkn M₂ (fun i => F i) =
      Auto.prismForm n k hk hkn (fun y => M₁ y - M₂ y)
        (fun i => F i) := by sorry
