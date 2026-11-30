-- Prove2me | Theorems.hex_8b.hex_2f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernel_coordinate_distance
-- name    : Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernel_coordinate_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:46:11.526139+00:00
-- url     : https://prove2.me/theorems/8b2f37f5-62fe-5d11-b17a-67e76e70c3b4
-- title:
--   aux case Three: scratch case Three central Lambda h Kernel coordinate distance
-- statement:
--   The aux case Three construction uses the scratch case Three central Lambda h Kernel coordinate distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13058-L13123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13058-L13123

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

theorem Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernel_coordinate_distance {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e : Fin 2)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (s : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1)) (q.1 s) ≤
      ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
