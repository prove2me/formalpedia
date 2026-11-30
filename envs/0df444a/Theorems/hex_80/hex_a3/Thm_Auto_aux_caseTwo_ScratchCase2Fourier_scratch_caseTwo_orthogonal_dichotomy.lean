-- Prove2me | Theorems.hex_80.hex_a3.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_dichotomy
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_dichotomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:56.93799+00:00
-- url     : https://prove2.me/theorems/80a36a79-3459-5140-98e1-5495caa06818
-- title:
--   Scratch Case2 Fourier: scratch case Two orthogonal dichotomy
-- statement:
--   The Scratch Case2 Fourier construction uses the scratch case Two orthogonal dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8452-L8498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8452-L8498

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_dichotomy (x y : ℝ) :
    |x| ≤ 3 * |(-x + y) / Real.sqrt 2| ∨
      |(x + y) / Real.sqrt 2| ≤ 3 * |y| := by sorry
