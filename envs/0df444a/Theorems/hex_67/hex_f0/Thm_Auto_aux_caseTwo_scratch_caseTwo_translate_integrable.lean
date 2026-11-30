-- Prove2me | Theorems.hex_67.hex_f0.Thm_Auto_aux_caseTwo_scratch_caseTwo_translate_integrable
-- name    : Auto.aux_caseTwo.scratch_caseTwo_translate_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:36.59602+00:00
-- url     : https://prove2.me/theorems/67f08f52-abd2-564a-a0ca-9806912aab5e
-- title:
--   aux case Two: scratch case Two translate integrable
-- statement:
--   Translation converts the centered two-coordinate bracket slice used by the existing
--   Case-1 integrability lemma into the arbitrary `v-p` slice needed in Case 2.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9514-L9529
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9514-L9529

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

theorem Auto.aux_caseTwo.scratch_caseTwo_translate_integrable
    (B : RealPlane → ℝ) (v : RealPlane)
    (hcentered : Integrable (fun p : ℝ =>
      B (-(v.2 - v.1) / 2 - p, (v.2 - v.1) / 2 - p))) :
    Integrable (fun p : ℝ => B (v.1 - p, v.2 - p)) := by sorry
