-- Prove2me | Theorems.hex_76.hex_92.Thm_Auto_aux_sequenceDistance_scale_hKernelShiftedScale_le_one
-- name    : Auto.aux_sequenceDistance_scale_hKernelShiftedScale_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:28:29.66383+00:00
-- url     : https://prove2.me/theorems/76923355-1bab-5717-9ecc-e774960549ac
-- title:
--   Auto: aux sequence Distance scale h Kernel Shifted Scale le one
-- statement:
--   This auxiliary estimate gives the one-step distance control for each of the shifted scales
--   appearing in the six-element multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1205-L1221
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1205-L1221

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

theorem Auto.aux_sequenceDistance_scale_hKernelShiftedScale_le_one {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (m r : Fin 2) :
    SequenceDistance (γ.scales i r) (aux_hKernelShiftedScale γ i m r) ≤ 1 := by sorry
