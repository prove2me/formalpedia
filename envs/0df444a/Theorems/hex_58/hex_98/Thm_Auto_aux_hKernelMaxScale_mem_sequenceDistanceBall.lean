-- Prove2me | Theorems.hex_58.hex_98.Thm_Auto_aux_hKernelMaxScale_mem_sequenceDistanceBall
-- name    : Auto.aux_hKernelMaxScale_mem_sequenceDistanceBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:10.866225+00:00
-- url     : https://prove2.me/theorems/58986206-4f74-497a-8f62-d7b649c5027b
-- title:
--   Auto: aux h Kernel Max Scale mem sequence Distance Ball
-- statement:
--   This auxiliary membership proof supplies the distance condition for the maximum scales
--   used in the `u(i)=0` part of the kernel Gaussian multiset.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1267-L1287
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1267-L1287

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

theorem Auto.aux_hKernelMaxScale_mem_sequenceDistanceBall {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (m : Fin 2) :
    aux_hKernelMaxScale γ i m ∈
      sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) := by sorry
