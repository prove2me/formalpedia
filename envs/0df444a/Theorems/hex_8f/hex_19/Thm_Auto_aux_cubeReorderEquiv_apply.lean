-- Prove2me | Theorems.hex_8f.hex_19.Thm_Auto_aux_cubeReorderEquiv_apply
-- name    : Auto.aux_cubeReorderEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:23.86978+00:00
-- url     : https://prove2.me/theorems/8f194af7-9b7c-457a-a34a-6caf649e05d2
-- title:
--   Auto: aux cube Reorder Equiv apply
-- statement:
--   The literal coordinate formula for the cube Fubini rearrangement.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L492-L494
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L492-L494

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

theorem Auto.aux_cubeReorderEquiv_apply (d r : ℕ)
    (u : RealVector d) (y : RealVector d) (x : RealVector r) :
    aux_cubeReorderEquiv d r (u, (y, x)) = ((y, u), x) := by sorry
