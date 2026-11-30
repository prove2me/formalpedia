-- Prove2me | Theorems.hex_85.hex_f3.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_decay_two
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_decay_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:09.761393+00:00
-- url     : https://prove2.me/theorems/85f39c37-6532-52e5-8286-ebf5597d3dda
-- title:
--   Scratch Case2 Fourier: scratch case Two orthogonal decay two
-- statement:
--   The Scratch Case2 Fourier construction uses the scratch case Two orthogonal decay two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8500-L8532
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8500-L8532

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
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_decay_two (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBump 2 lam y *
      scaledBracketBump 2 t ((-x + y) / Real.sqrt 2) ≤
      9 *
        (scaledBracketBump 2 lam y * scaledBracketBump 2 t x +
          scaledBracketBump 2 lam ((x + y) / Real.sqrt 2) *
            scaledBracketBump 2 t ((-x + y) / Real.sqrt 2)) := by sorry
