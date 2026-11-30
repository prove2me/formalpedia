-- Prove2me | Theorems.hex_86.hex_a4.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_within_max
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_within_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:18.924376+00:00
-- url     : https://prove2.me/theorems/86a42d6b-6fbe-5d31-a37b-c6c34c294d74
-- title:
--   Scratch Case2 Witness: case Two within max
-- statement:
--   Pointwise maxima preserve a common finite distance-ball comparison.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10197-L10203
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10197-L10203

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
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_within_max {a q₀ q₁ : ℤ → ℝ} {d : ℕ}
    (hq₀ : WithinSequenceDistance a q₀ d) (hq₁ : WithinSequenceDistance a q₁ d) :
    WithinSequenceDistance a (fun j => max (q₀ j) (q₁ j)) d := by sorry
