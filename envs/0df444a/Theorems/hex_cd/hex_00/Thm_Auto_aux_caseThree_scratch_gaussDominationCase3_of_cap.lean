-- Prove2me | Theorems.hex_cd.hex_00.Thm_Auto_aux_caseThree_scratch_gaussDominationCase3_of_cap
-- name    : Auto.aux_caseThree.scratch_gaussDominationCase3_of_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:05:42.227291+00:00
-- url     : https://prove2.me/theorems/cd001d0e-dfdd-5e57-8943-5e031ddfd92a
-- title:
--   aux case Three: scratch gauss Domination Case3 of cap
-- statement:
--   The complete Case-3 theorem, conditional only on raising the global finite
--   cardinality cap to the honest value 36.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14079-L14103
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14079-L14103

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
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_gaussDominationCase3_of_cap {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hzero : ι.1.1 = 0)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ)
    (hcap : 36 ≤ C_gaussianDominationCombinedCard) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by sorry
