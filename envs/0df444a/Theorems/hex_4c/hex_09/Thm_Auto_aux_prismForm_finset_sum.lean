-- Prove2me | Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum
-- name    : Auto.aux_prismForm_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:28:40.870555+00:00
-- url     : https://prove2.me/theorems/4c09a774-2e74-5676-b3a1-dd783505346d
-- title:
--   Auto: aux prism Form finset sum
-- statement:
--   The Auto construction uses the aux prism Form finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3008-L3061
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3008-L3061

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

theorem Auto.aux_prismForm_finset_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α : Type*} (s : Finset α) (M : α → Auto.MKernel k)
    (hM : ∀ a ∈ s, MemW0 (M a))
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) :
    Auto.prismForm n k hk hkn (fun y => ∑ a ∈ s, M a y)
        (fun i => F i) =
      ∑ a ∈ s, Auto.prismForm n k hk hkn (M a) (fun i => F i) := by sorry
