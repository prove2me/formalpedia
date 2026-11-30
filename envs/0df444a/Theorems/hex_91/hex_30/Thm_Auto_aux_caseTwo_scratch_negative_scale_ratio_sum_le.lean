-- Prove2me | Theorems.hex_91.hex_30.Thm_Auto_aux_caseTwo_scratch_negative_scale_ratio_sum_le
-- name    : Auto.aux_caseTwo.scratch_negative_scale_ratio_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:56:14.909532+00:00
-- url     : https://prove2.me/theorems/9130d299-8c99-569b-a932-719f35c77199
-- title:
--   aux case Two: scratch negative scale ratio sum le
-- statement:
--   The aux case Two construction uses the scratch negative scale ratio sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9929-L9949
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9929-L9949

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

theorem Auto.aux_caseTwo.scratch_negative_scale_ratio_sum_le
    (lambda t0 t1 : ℝ) (h : ℤ) (hlambda : 0 ≤ lambda)
    (ht0 : 0 < t0) (ht1 : 0 < t1)
    (h0 : lambda / t0 ≤ (2 : ℝ) ^ h)
    (h1 : lambda / t1 ≤ (2 : ℝ) ^ h) :
    lambda * (t0⁻¹ + t1⁻¹) ≤ (2 : ℝ) ^ (h + 1) := by sorry
