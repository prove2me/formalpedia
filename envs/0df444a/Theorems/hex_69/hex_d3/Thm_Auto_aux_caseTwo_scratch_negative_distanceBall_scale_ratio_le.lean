-- Prove2me | Theorems.hex_69.hex_d3.Thm_Auto_aux_caseTwo_scratch_negative_distanceBall_scale_ratio_le
-- name    : Auto.aux_caseTwo.scratch_negative_distanceBall_scale_ratio_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:54:37.839004+00:00
-- url     : https://prove2.me/theorems/69d32d55-f2ea-5ffc-b4a6-99d5ee4a5b00
-- title:
--   aux case Two: scratch negative distance Ball scale ratio le
-- statement:
--   The aux case Two construction uses the scratch negative distance Ball scale ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9905-L9927
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9905-L9927

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_negative_distanceBall_scale_ratio_le
    {a b : ℤ → ℝ} (ha : SpacedSequence a) {d : ℕ}
    (hb : b ∈ sequenceDistanceBall a (d : WithTop ℕ))
    (h : ℤ) (hh : h < 0) (j : ℤ) :
    ((2 : ℝ) ^ (h + 1) * a (j - (d : ℤ) - 1)) / b j ≤ (2 : ℝ) ^ h := by sorry
