-- Prove2me | Theorems.hex_a9.hex_a1.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_ratio_of_package
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_ratio_of_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:05:59.509002+00:00
-- url     : https://prove2.me/theorems/a9a1ea86-67b3-5864-a978-10f784bb84c0
-- title:
--   Scratch Case2 Cohesive: scratch case Two ratio of package
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two ratio of package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10634-L10657
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10634-L10657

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_ratio_of_package {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) :
    scratch_caseTwoLambda γ ι i j * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤
      (2 : ℝ) ^ (ι.1.1 + 1) := by sorry
