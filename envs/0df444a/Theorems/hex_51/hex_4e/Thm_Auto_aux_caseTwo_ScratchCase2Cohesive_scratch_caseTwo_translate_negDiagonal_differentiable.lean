-- Prove2me | Theorems.hex_51.hex_4e.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_translate_negDiagonal_differentiable
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_translate_negDiagonal_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:18:47.539755+00:00
-- url     : https://prove2.me/theorems/514e0096-a38c-5c65-9f1d-7c8646a1e42f
-- title:
--   Scratch Case2 Cohesive: scratch case Two translate neg Diagonal differentiable
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two translate neg Diagonal differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11310-L11328
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11310-L11328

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_translate_negDiagonal_differentiable {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane) (p : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p := by sorry
