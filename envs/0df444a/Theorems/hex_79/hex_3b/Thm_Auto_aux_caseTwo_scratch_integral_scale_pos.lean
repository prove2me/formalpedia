-- Prove2me | Theorems.hex_79.hex_3b.Thm_Auto_aux_caseTwo_scratch_integral_scale_pos
-- name    : Auto.aux_caseTwo.scratch_integral_scale_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:52.909795+00:00
-- url     : https://prove2.me/theorems/793b5a9e-7877-53a6-b422-be04accc130d
-- title:
--   aux case Two: scratch integral scale pos
-- statement:
--   The aux case Two construction uses the scratch integral scale pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9699-L9703
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9699-L9703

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

theorem Auto.aux_caseTwo.scratch_integral_scale_pos (c : ℝ) (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ p : ℝ, c * g (c * p)) = ∫ x : ℝ, g x := by sorry
