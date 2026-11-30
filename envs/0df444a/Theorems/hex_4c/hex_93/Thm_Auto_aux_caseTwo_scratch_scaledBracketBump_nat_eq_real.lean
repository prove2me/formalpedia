-- Prove2me | Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real
-- name    : Auto.aux_caseTwo.scratch_scaledBracketBump_nat_eq_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:43:06.204701+00:00
-- url     : https://prove2.me/theorems/4c93de13-4b9d-4286-97a9-05ba67696623
-- title:
--   aux case Two: scratch scaled Bracket Bump nat eq real
-- statement:
--   The aux case Two construction uses the scratch scaled Bracket Bump nat eq real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7987-L7993
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7987-L7993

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

theorem Auto.aux_caseTwo.scratch_scaledBracketBump_nat_eq_real (N : ℕ) (s x : ℝ) :
    scaledBracketBump N s x = scaledBracketBumpReal (N : ℝ) s x := by sorry
