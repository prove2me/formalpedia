-- Prove2me | Theorems.hex_73.hex_bc.Thm_Auto_aux_increaseDataKernel_memKernelSequence
-- name    : Auto.aux_increaseDataKernel_memKernelSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:33.124131+00:00
-- url     : https://prove2.me/theorems/73bc88b6-0df6-5389-be2f-8654703f236d
-- title:
--   Auto: aux increase Data Kernel mem Kernel Sequence
-- statement:
--   The raw kernel in `IncreaseData` is a Wiener kernel sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L66-L123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L66-L123

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_increaseDataKernel_memKernelSequence {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) :
    MemKernelSequence (γ.k + 1) (aux_increaseDataKernel γ hkn i ι) := by sorry
