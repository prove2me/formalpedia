-- Prove2me | Theorems.hex_93.hex_b7.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoScales_distance_bound
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoScales_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:01:07.774422+00:00
-- url     : https://prove2.me/theorems/93b71c08-a624-55fa-8b4a-c93641813e5b
-- title:
--   Scratch Case2 Witness: case Two Scales distance bound
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Scales distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10321-L10366
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10321-L10366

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

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoScales_distance_bound {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (h : ℕ) (hlam_mem : SpacedSequence lam)
    (hlam : WithinSequenceDistance (γ.scales i 1) lam (geometricDelta γ + h))
    (b : ℕ) (m : Fin 2 → ℕ) :
    sequencePairDistance (caseTwoScales γ i lam b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + h + aux_natPairWeight m : ℕ) : WithTop ℕ) := by sorry
