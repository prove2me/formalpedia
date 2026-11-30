-- Prove2me | Theorems.hex_9c.hex_d0.Thm_Auto_aux_le_iSup_of_tendsto_error
-- name    : Auto.aux_le_iSup_of_tendsto_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:26:52.991381+00:00
-- url     : https://prove2.me/theorems/9cd0f1ee-3707-506b-8740-701680b99324
-- title:
--   Auto: aux le i Sup of tendsto error
-- statement:
--   The Auto construction uses the aux le i Sup of tendsto error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3323-L3329
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3323-L3329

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

theorem Auto.aux_le_iSup_of_tendsto_error {a S : ℝ≥0∞} {e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (nhds 0)) (h : ∀ N, a ≤ S + e N) : a ≤ S := by sorry
