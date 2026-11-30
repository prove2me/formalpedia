-- Prove2me | Theorems.hex_63.hex_e5.Thm_Auto_aux_caseThree_scratch_caseThree_HPackage_explicit
-- name    : Auto.aux_caseThree.scratch_caseThree_HPackage_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:33:27.819539+00:00
-- url     : https://prove2.me/theorems/63e51575-50fd-53b0-b4f2-cff1b9864936
-- title:
--   aux case Three: scratch case Three HPackage explicit
-- statement:
--   The aux case Three construction uses the scratch case Three HPackage explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12451-L12472
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12451-L12472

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

theorem Auto.aux_caseThree.scratch_caseThree_HPackage_explicit {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) :
    aux_HKernelGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by sorry
