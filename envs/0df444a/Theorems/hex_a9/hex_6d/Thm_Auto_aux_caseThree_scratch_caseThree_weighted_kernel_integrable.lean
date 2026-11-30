-- Prove2me | Theorems.hex_a9.hex_6d.Thm_Auto_aux_caseThree_scratch_caseThree_weighted_kernel_integrable
-- name    : Auto.aux_caseThree.scratch_caseThree_weighted_kernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:09.987318+00:00
-- url     : https://prove2.me/theorems/a96d17ce-5173-5d07-9842-e60567bf40ab
-- title:
--   aux case Three: scratch case Three weighted kernel integrable
-- statement:
--   Every central-rho/H-package occurrence has an integrable nonnegative majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12401-L12449
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12401-L12449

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

theorem Auto.aux_caseThree.scratch_caseThree_weighted_kernel_integrable
    (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) (lam : ℝ)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) := by sorry
