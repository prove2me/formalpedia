-- Prove2me | Theorems.hex_b5.hex_3d.Thm_Auto_aux_caseThree_scratch_caseThree_lambdaMinus_hKernelShiftedScale_distance
-- name    : Auto.aux_caseThree.scratch_caseThree_lambdaMinus_hKernelShiftedScale_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:33:47.718133+00:00
-- url     : https://prove2.me/theorems/b53df98a-a6c0-5af8-8d7c-f674061385b2
-- title:
--   aux case Three: scratch case Three lambda Minus h Kernel Shifted Scale distance
-- statement:
--   The lower central rho scale is within the exact `2 Δ` pair-distance budget
--   of each basic shifted H scale.  The slack comes from the `+1` in
--   `geometricDelta`: the possible extra backwards shift is paid for by the
--   same-index scale-pair distance.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12907-L12957
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12907-L12957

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

theorem Auto.aux_caseThree.scratch_caseThree_lambdaMinus_hKernelShiftedScale_distance {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (m r : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l - 1))
      (aux_hKernelShiftedScale γ i m r) ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
