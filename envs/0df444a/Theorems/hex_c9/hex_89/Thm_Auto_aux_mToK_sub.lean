-- Prove2me | Theorems.hex_c9.hex_89.Thm_Auto_aux_mToK_sub
-- name    : Auto.aux_mToK_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:59:17.984686+00:00
-- url     : https://prove2.me/theorems/c989a20e-6558-5f31-9e80-512d77ad72ab
-- title:
--   Auto: aux m To K sub
-- statement:
--   The Auto construction uses the aux m To K sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3265-L3277
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3265-L3277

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

theorem Auto.aux_mToK_sub {k : ℕ} (hk : 1 ≤ k)
    (M₁ M₂ : Auto.MKernel k)
    (hM₁ : MemW0 M₁) (hM₂ : MemW0 M₂) :
    Auto.mToK k hk (fun y => M₁ y - M₂ y) =
      fun z => Auto.mToK k hk M₁ z -
        Auto.mToK k hk M₂ z := by sorry
