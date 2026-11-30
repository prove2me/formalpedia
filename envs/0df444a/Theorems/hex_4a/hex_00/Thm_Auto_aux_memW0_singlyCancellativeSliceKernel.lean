-- Prove2me | Theorems.hex_4a.hex_00.Thm_Auto_aux_memW0_singlyCancellativeSliceKernel
-- name    : Auto.aux_memW0_singlyCancellativeSliceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:03.308061+00:00
-- url     : https://prove2.me/theorems/4a005e4c-4010-5c32-b81d-c4ec8a4dee7f
-- title:
--   Auto: aux mem W0 singly Cancellative Slice Kernel
-- statement:
--   The slice kernel is in $W_0$.  This supplies the kernel hypothesis of
--   `cubeBLInequality` in the B² term of Proposition
--   `Auto.singlyCancellativeKernel_memW0`, formalized by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4170-L4178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4170-L4178

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_singlyCancellativeSliceKernel (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) :
    MemW0 (aux_singlyCancellativeSliceKernel k rho) := by sorry
