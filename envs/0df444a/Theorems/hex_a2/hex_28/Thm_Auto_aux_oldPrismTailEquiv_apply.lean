-- Prove2me | Theorems.hex_a2.hex_28.Thm_Auto_aux_oldPrismTailEquiv_apply
-- name    : Auto.aux_oldPrismTailEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:06.079964+00:00
-- url     : https://prove2.me/theorems/a228ad17-5739-48d4-bab6-c99944936a2c
-- title:
--   Auto: aux old Prism Tail Equiv apply
-- statement:
--   Auxiliary literal formula for `aux_oldPrismTailEquiv`, used by
--   `aux_singlyCancellativeA2SourceSquareReorder` in the proof of
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5634-L5642
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5634-L5642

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

theorem Auto.aux_oldPrismTailEquiv_apply (k d : ℕ) (x : RealVector (d + 1)) :
    aux_oldPrismTailEquiv k d x = aux_oldPrismTail k d x := by sorry
