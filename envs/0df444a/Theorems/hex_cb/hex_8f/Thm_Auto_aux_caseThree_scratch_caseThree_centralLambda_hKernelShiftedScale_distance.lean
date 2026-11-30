-- Prove2me | Theorems.hex_cb.hex_8f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernelShiftedScale_distance
-- name    : Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelShiftedScale_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:45.431458+00:00
-- url     : https://prove2.me/theorems/cb8fccb4-ac01-5849-97a5-477624ccc52d
-- title:
--   aux case Three: scratch case Three central Lambda h Kernel Shifted Scale distance
-- statement:
--   Both central Case 3 rho scales have the exact `2 Δ` comparison with every
--   basic shifted H scale.  The `e = 0` case is `λ₋`; `e = 1` is `λ₊`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12963-L13013
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12963-L13013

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

theorem Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernelShiftedScale_distance {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e m r : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1))
      (aux_hKernelShiftedScale γ i m r) ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by sorry
