-- Prove2me | Theorems.hex_4c.hex_b8.Thm_Auto_aux_hKernelShiftedScale_mem_sequenceDistanceBall
-- name    : Auto.aux_hKernelShiftedScale_mem_sequenceDistanceBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:45:54.171144+00:00
-- url     : https://prove2.me/theorems/4cb8531a-a888-576c-8b32-92f13a57f64a
-- title:
--   Auto: aux h Kernel Shifted Scale mem sequence Distance Ball
-- statement:
--   This auxiliary membership proof supplies the distance condition for each shifted scale in
--   the kernel Gaussian multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1227-L1252
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1227-L1252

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

theorem Auto.aux_hKernelShiftedScale_mem_sequenceDistanceBall {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (m r : Fin 2) :
    aux_hKernelShiftedScale γ i m r ∈
      sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) := by sorry
