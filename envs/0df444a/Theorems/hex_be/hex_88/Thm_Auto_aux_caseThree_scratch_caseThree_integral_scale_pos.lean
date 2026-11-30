-- Prove2me | Theorems.hex_be.hex_88.Thm_Auto_aux_caseThree_scratch_caseThree_integral_scale_pos
-- name    : Auto.aux_caseThree.scratch_caseThree_integral_scale_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:30:32.615212+00:00
-- url     : https://prove2.me/theorems/be882a53-9fa0-5955-809d-fbc19b2afc7a
-- title:
--   aux case Three: scratch case Three integral scale pos
-- statement:
--   The aux case Three construction uses the scratch case Three integral scale pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12209-L12214
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12209-L12214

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_integral_scale_pos (c : ℝ) (hc : 0 < c)
    (g : ℝ → ℝ) :
    (∫ p : ℝ, c * g (c * p)) = ∫ x : ℝ, g x := by sorry
