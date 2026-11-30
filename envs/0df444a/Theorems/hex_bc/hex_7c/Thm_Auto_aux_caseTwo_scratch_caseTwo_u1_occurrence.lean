-- Prove2me | Theorems.hex_bc.hex_7c.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_occurrence
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u1_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:53:11.732075+00:00
-- url     : https://prove2.me/theorems/bc7ce42f-9f7a-5667-8670-c9615a88002d
-- title:
--   aux case Two: scratch case Two u1 occurrence
-- statement:
--   The aux case Two construction uses the scratch case Two u1 occurrence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9705-L9805
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9705-L9805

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u1_occurrence
    (w0 w1 lam t0 t1 : ℝ) (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hlam_t0 : Real.sqrt 2 * lam ≤ t0) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 t0 (Real.sqrt 2 * w0) *
        scaledBracketBump 2 t1 (Real.sqrt 2 * w1) := by sorry
