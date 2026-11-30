-- Prove2me | Theorems.hex_c6.hex_4c.Thm_Auto_aux_caseTwo_scratch_scale_mul_scaledBracketBump_le_one
-- name    : Auto.aux_caseTwo.scratch_scale_mul_scaledBracketBump_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:33.500687+00:00
-- url     : https://prove2.me/theorems/c64cd595-e5cc-51c2-b85c-4b1594547088
-- title:
--   aux case Two: scratch scale mul scaled Bracket Bump le one
-- statement:
--   The aux case Two construction uses the scratch scale mul scaled Bracket Bump le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9236-L9243
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9236-L9243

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

theorem Auto.aux_caseTwo.scratch_scale_mul_scaledBracketBump_le_one (N : ℕ) (s x : ℝ) (hs : 0 < s) :
    s * scaledBracketBump N s x ≤ 1 := by sorry
